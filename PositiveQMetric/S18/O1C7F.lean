import PositiveQMetric.S18.O1C7Asm
import PositiveQMetric.S18.O1CertS

/-!
# O1C7F: field 4's O1C7 with its finite template family exposed (O16C7's B5)

**Target** (packet O1C7F). `T18F4O1C7` (`S18/C7Rev.lean:725`) gives templates `Θ z J k`, `fL z J k`,
`UL z J k` for `k ∈ ℕ` with no finiteness, while the record's bins (`ℕ × Fin nc × Fin J × ℕ`,
`s18b2Bins`, the `Fin nc` component being the template class) and the pigeonhole over them need finitely
many template classes (O16C7, B5; ruling Q70: "O1C7 must expose its finite template family").

`T18F4O1C7F` is `T18F4O1C7` with ONE added conjunct at the chosen shift, the **periodic template index**:
`∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧ UL z J k = UL z J (k % N)`.
So the template classes are `k % N : Fin N`, uniformly in the centre `z` and the level `J` (the same class
index at every label), and the working event only needs `k < N` (`t18pdc3bWork_iff_lt`,
`t18pdc3bWork_iff_fin`); the family is finite in the `(Set.range …).Finite` sense too
(`o1c7F_range_finite`).

**Theorems.**
* `o1c7F_of_certS : O1C7CertSAll p → T18F4O1C7F p` (same certificate input as `o1c7_of_certS`), from the
  pointwise form `o1c7F_at_of_certS`; plug `o1c7F_of_construct : O1CertSConstructInputAll p → T18F4O1C7F p`.
* `T18F4O1C7F.toO1C7 : T18F4O1C7F p → T18F4O1C7 p` (drop the conjunct).

**Route.** `o1c7_at_of_certS`'s proof verbatim, with ONE change: its family `T σ` has finite range
(`hfin σ`), so there is `N > 0` with every `T σ k` already among `T σ 0, …, T σ (N-1)`
(`o1c7F_exists_period`: first-occurrence indices are finite, by injectivity on them into the finite
range, hence bounded). The templates are placed as `Θ z J k := place K (T σ (k % N)).2.1 z (64^J)`.
Periodicity is `Nat.mod_mod`; the contract and the Cameron–Martin bound hold for every index already; in
the per-trial bound, a witness `k` of the own-record working event is replaced by its first occurrence
`m < N` (`T σ m = T σ k`, `m % N = m`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The statement -/

/-- **O1C7F — `T18F4O1C7` with the finite template family exposed** (O16C7's B5, ruling Q70). Verbatim
`T18F4O1C7`, plus one conjunct at the chosen shift: the template index is periodic with some period
`N > 0`, `Θ z J k = Θ z J (k % N)` (and the same for `fL`, `UL`), uniformly in `z` and `J`. So the
template classes are `k % N ∈ Fin N` (the record's `Fin nc` bin component with `nc := N`). -/
def T18F4O1C7F (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η : ℝ, 0 < η →
    ∃ (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      ∀ σ₁ : ℤ, ∃ σ : ℤ, σ₁ ≤ σ ∧
        ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
          (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
          (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
          O1BoxAgreeC7 K K₀ ∧
          (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
          (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
            UL z J k = UL z J (k % N)) ∧
          ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
            ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
            i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
              {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)}) ≤ ENNReal.ofReal η

/-- **`T18F4O1C7F → T18F4O1C7`** (drop the periodicity conjunct). -/
theorem T18F4O1C7F.toO1C7 {p : Parameters} (h : T18F4O1C7F p) : T18F4O1C7 p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  obtain ⟨θa, r₀, ρ', v, h1, h2, h3, h4, h5, h6, hσ⟩ :=
    h hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  refine ⟨θa, r₀, ρ', v, h1, h2, h3, h4, h5, h6, fun σ₁ => ?_⟩
  obtain ⟨σ, hσ₁, K, fL, UL, Θ, hag, hctr, hcm, -, hbd⟩ := hσ σ₁
  exact ⟨σ, hσ₁, K, fL, UL, Θ, hag, hctr, hcm, hbd⟩

/-! ## §2. Consumer forms of the periodic index -/

/-- With a periodic template index, the working event only needs indices `k < N`. -/
theorem t18pdc3bWork_iff_lt {p : Parameters} (D E : Rule p)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) {N : ℕ}
    (hN : ∀ z J k, Θ z J k = Θ z J (k % N)) (h : Distribution p.d) (z : Space p.d) (j : ℤ)
    (hN0 : 0 < N) :
    t18pdc3bWork p D E Θ h z j ↔
      ∃ k < N, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ j) z (Θ z j k) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k % N, Nat.mod_lt k hN0, by rwa [← hN]⟩
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩

/-- With a periodic template index, the working event is the working event of the `Fin N`-indexed
family (the record's `Fin nc` bin component, `nc := N`). -/
theorem t18pdc3bWork_iff_fin {p : Parameters} (D E : Rule p)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) {N : ℕ}
    (hN : ∀ z J k, Θ z J k = Θ z J (k % N)) (hN0 : 0 < N) (h : Distribution p.d) (z : Space p.d)
    (j : ℤ) :
    t18pdc3bWork p D E Θ h z j ↔
      t18pdc3bWork p D E (fun z' j' (k : Fin N) => Θ z' j' (k : ℕ)) h z j := by
  rw [t18pdc3bWork_iff_lt D E Θ hN h z j hN0]
  constructor
  · rintro ⟨k, hk, hmem⟩
    exact ⟨⟨k, hk⟩, hmem⟩
  · rintro ⟨k, hmem⟩
    exact ⟨k, k.isLt, hmem⟩

/-- With a periodic template index, the template family is finite as a family of placed data
(the `(Set.range …).Finite` form). -/
theorem o1c7F_range_finite {d : ℕ} {β γ : Type*} (Θ : Space d → ℤ → ℕ → T18PDc3bArmData d)
    (fL : Space d → ℤ → ℕ → β) (UL : Space d → ℤ → ℕ → γ) {N : ℕ} (hN0 : 0 < N)
    (hN : ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
      UL z J k = UL z J (k % N)) :
    (Set.range fun k : ℕ => fun (z : Space d) (J : ℤ) => (Θ z J k, fL z J k, UL z J k)).Finite := by
  have hsub : (Set.range fun k : ℕ => fun (z : Space d) (J : ℤ) => (Θ z J k, fL z J k, UL z J k)) ⊆
      Set.range fun k : Fin N => fun (z : Space d) (J : ℤ) =>
        (Θ z J (k : ℕ), fL z J (k : ℕ), UL z J (k : ℕ)) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨k % N, Nat.mod_lt k hN0⟩, ?_⟩
    funext z J
    obtain ⟨h1, h2, h3⟩ := hN z J k
    simp only [h1, h2, h3]
  exact (Set.finite_range _).subset hsub

/-! ## §3. A finite-range sequence has all its values among its first `N` terms -/

/-- **First occurrences.** If `T : ℕ → α` has finite range, there is `N > 0` such that every value
`T k` is already `T m` for some `m < N`. -/
theorem o1c7F_exists_period {α : Type*} (T : ℕ → α) (hfin : (range T).Finite) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ m < N, T m = T k := by
  classical
  -- the first-occurrence indices
  set A : Set ℕ := {k | ∀ m < k, T m ≠ T k} with hA
  have hinj : Set.InjOn T A := by
    intro k₁ hk₁ k₂ hk₂ he
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact absurd he (hk₂ k₁ hlt)
    · exact heq
    · exact absurd he.symm (hk₁ k₂ hgt)
  have hAfin : A.Finite :=
    Set.Finite.of_finite_image (hfin.subset (Set.image_subset_range T A)) hinj
  obtain ⟨B, hB⟩ := hAfin.bddAbove
  refine ⟨B + 1, Nat.succ_pos B, fun k => ?_⟩
  have hex : ∃ m, T m = T k := ⟨k, rfl⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  have hmem : Nat.find hex ∈ A := by
    intro m hm he
    exact Nat.find_min hex hm (he.trans (Nat.find_spec hex))
  exact Nat.lt_succ_of_le (hB hmem)

/-! ## §4. The target -/

/-- **O1C7F at one input (pointwise form).** Same hypotheses as `o1c7_at_of_certS`; the conclusion is
`T18F4O1C7F`'s body at `η` (i.e. `T18F4O1C7`'s plus the periodic template index). -/
theorem o1c7F_at_of_certS (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ)
    (hc : ∀ J : ℤ, 0 < c ((64 : ℝ) ^ J)) (ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1)
    (b₂ c₁ : ℝ) (K₀ : T18C7Consts) {η : ℝ} (hη : 0 < η)
    (HC0 : O1CertInputC7rS p D E c c₁ ARev pRev b₂ (η / 2) K₀) :
    ∃ (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      ∀ σ₁ : ℤ, ∃ σ : ℤ, σ₁ ≤ σ ∧
        ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
          (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
          (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
          O1BoxAgreeC7 K K₀ ∧
          (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
          (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
            UL z J k = UL z J (k % N)) ∧
          ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
            ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
            i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
              {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)}) ≤ ENNReal.ofReal η := by
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨θa, r₀, v, hθa, hlo, hhi, hv, HC⟩ := HC0
  obtain ⟨ρ', T, σR, m, u, θb, hρ0, hρ1, hfin, hok, hθb, hR⟩ :=
    o1box_inputG_of_cert p D E c ARev pRev b₂ (η / 2) _ _ v HC
  have hr : ∀ J : ℤ, (0 : ℝ) < (64 : ℝ) ^ J := fun J => zpow_pos (by norm_num) J
  have hd : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  -- the own-record working event and its null-measurability (as in `o1c7_at_of_certS`)
  have hBB := t18pdbc_boundedBalls p hQ
  let WorkO : ℤ → Distribution p.d → Space p.d → ℤ → Prop := fun σ h z J =>
    t18pdc3bWork p D E (fun z' J' k => o1certPlaceC7S p.ξ.1 c c₁ (T σ k) z' ((64 : ℝ) ^ J')) h
      (z + v J) J
  have hW : ∀ σ z J, NullMeasurableSet {h | WorkO σ h z J} (i11Law p) := by
    intro σ z J
    obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre (hBB D hD)
    obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre (hBB E hE)
    exact t18d1r4_nullMeasurable_work p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
      (hGD.and hGE) (fun h hh => hvD h hh.1) (fun h hh => hvE h hh.2)
      (fun z' J' k => o1certPlaceC7S p.ξ.1 c c₁ (T σ k) z' ((64 : ℝ) ^ J'))
      (fun z' J' k => (o1box_C7r_ctr p.ξ.1 c c₁ (T σ k).1 (hok σ k).2 z' (hr J')).1.adm)
      (fun z' J' k => (o1box_C7r_ctr p.ξ.1 c c₁ (T σ k).1 (hok σ k).2 z' (hr J')).1.armAdm)
      (z + v J) J
  obtain ⟨σ₀, hσ₀⟩ := o1p_marginal_of_boxRestore p hD hE hDpre hEpre (hBB D hD) (hBB E hE) c
    hp0 hp1 hρ0 hρ1 b₂ WorkO hW (o1placedCen v u) hθb hη2 σR hR
  refine ⟨θa, r₀, ρ', v, hθa, hlo, hhi, hv, hρ0, hρ1, fun σ₁ => ?_⟩
  set σ : ℤ := max σ₁ σ₀ with hσdef
  refine ⟨σ, le_max_left _ _, ?_⟩
  -- one record at this shift: the minimum threshold and the maximum general bound
  have hne : (range (T σ)).Nonempty := ⟨T σ 0, mem_range_self 0⟩
  obtain ⟨tb, htbS, htb⟩ := Set.exists_min_image (range (T σ)) (fun t => t.1.b') (hfin σ) hne
  obtain ⟨tr, htrS, htr⟩ := Set.exists_max_image (range (T σ)) (fun t => t.1.rG) (hfin σ) hne
  obtain ⟨kb, rfl⟩ := htbS
  obtain ⟨kr, rfl⟩ := htrS
  set K : T18C7Consts := o1c7Rec K₀ (T σ kb).1.b' (T σ kr).1.rG (T σ kb).1.h_thr.2.1
    (T σ kr).1.h_thr.2.2.2.2 with hKdef
  have hagK : ∀ k, O1BoxAgreeC7 (T σ k).1 K := fun k => (hok σ k).1
  have hokK : ∀ k, O1BoxOKC7r K (T σ k).2 := fun k =>
    o1c7_okC7r_congr (K₂ := K) (hok σ k).1.1 (hok σ k).1.2.1 (hok σ k).1.2.2.1
      (hok σ k).1.2.2.2.2.2.2.2.2.2.2.2.2 (hok σ k).2
  -- the finite template family: the period `N` (first occurrences of `T σ`)
  obtain ⟨N, hN0, hNocc⟩ := o1c7F_exists_period (T σ) (hfin σ)
  let Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d := fun z J k =>
    o1boxPlaceC7 p.ξ.1 c c₁ K (T σ (k % N)).2.1 z ((64 : ℝ) ^ J)
  have hfin2 : (range fun k => (T σ k).2).Finite := by
    have : (range fun k => (T σ k).2) = Prod.snd '' range (T σ) := range_comp Prod.snd (T σ)
    rw [this]; exact (hfin σ).image _
  obtain ⟨M, hM0, hM⟩ := o1c7_cm_placed hd (fun _ => K) (fun k => (T σ k).2) hfin2 hokK
  have hper : ∀ z J k, Θ z J k = Θ z J (k % N) := by
    intro z J k
    simp only [Θ, Nat.mod_mod]
  refine ⟨K, fun z J k => (Θ z J k).base.f, fun z J k => (Θ z J k).base.U, Θ,
    o1c7Rec_agree K₀ _ _ _ _,
    fun z J k => (o1box_C7r_ctr p.ξ.1 c c₁ K (hokK (k % N)) z (hr J)).1,
    ⟨M, hM0, fun z J k => hM z _ (hr J) (k % N)⟩,
    ⟨N, hN0, fun z J k => ⟨hper z J k, congrArg (fun θ => θ.base.f) (hper z J k),
      congrArg (fun θ => θ.base.U) (hper z J k)⟩⟩,
    fun j hj z x _ => ?_⟩
  -- the per-trial bound: drop the trial witness, compare with the own-record working event,
  -- replacing a witness index by its first occurrence `m < N`
  have hsub : {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)} ⊆
      {h | ¬ WorkO σ h z (j + σ)} := by
    intro h hn ⟨k, hk⟩
    obtain ⟨m, hmN, hTm⟩ := hNocc k
    refine hn ⟨m, ?_⟩
    show h ∈ t18pdc3bEvent D E _ _
      (o1boxPlaceC7 p.ξ.1 c c₁ K (T σ (m % N)).2.1 (z + v (j + σ)) ((64 : ℝ) ^ (j + σ)))
    rw [Nat.mod_eq_of_lt hmN, hTm]
    exact o1c7_event_mono D E p.ξ.1 c c₁ (hagK k) (htb _ (mem_range_self k))
      (htr _ (mem_range_self k)) (T σ k).2.1 _ (hc (j + σ)).le hk
  calc i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
        {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)})
      ≤ i11Law p {h | ¬ WorkO σ h z (j + σ)} :=
        measure_mono (inter_subset_right.trans hsub)
    _ ≤ ENNReal.ofReal (2 * (η / 2)) := hσ₀ σ (le_max_right _ _) j hj z
    _ = ENNReal.ofReal η := by rw [mul_div_cancel₀ η two_ne_zero]

/-- **O1C7F (Lemma 13.28 at C7 labels, finite template family exposed), from the same certificate
input as `o1c7_of_certS`** (`O1C7CertSAll`, used at `η/2`). -/
theorem o1c7F_of_certS (p : Parameters) (H : O1C7CertSAll p) : T18F4O1C7F p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  exact o1c7F_at_of_certS p hQ hD hDpre hE hEpre c (fun J => (hc _ (zpow_pos (by norm_num) J)).1)
    ARev pRev hp0 hp1 b₂ c₁ K₀ hη
    (H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ (η / 2) (half_pos hη))

/-- **Plug: O1C7F from Lemma 13.28's construction input** (as `C7Rev3`'s `.recount` does for O1C7:
`o1c7_of_certS p (o1certs_holds_all p h.o1)`). -/
theorem o1c7F_of_construct (p : Parameters) (H : O1CertSConstructInputAll p) : T18F4O1C7F p :=
  o1c7F_of_certS p (o1certs_holds_all p H)

/-- Consistency check: the new statement implies the old one along the same route
(`o1c7F_of_certS` then `.toO1C7` is a proof of `o1c7_of_certS`'s statement). -/
theorem o1c7_of_certS' (p : Parameters) (H : O1C7CertSAll p) : T18F4O1C7 p :=
  (o1c7F_of_certS p H).toO1C7

/-! ## §5. Probe -/

/-- **Probe (consistency at every input).** At `η ≥ 2` the conclusion of `T18F4O1C7F` holds outright,
from O1-Cert's `o1cert_C7rS_of_one_le` (one zero template carrying `K₀`), so the added conjunct is never
self-contradictory with the rest. -/
theorem o1c7F_at_of_two_le (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) (c : ℝ → ℝ)
    (hc : ∀ J : ℤ, 0 < c ((64 : ℝ) ^ J)) (ARev pRev : ℝ) (hp0 : 0 < pRev) (hp1 : pRev ≤ 1)
    (b₂ c₁ : ℝ) (K₀ : T18C7Consts) {η : ℝ} (hη : 2 ≤ η) :
    ∃ (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      ∀ σ₁ : ℤ, ∃ σ : ℤ, σ₁ ≤ σ ∧
        ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
          (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
          (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
          O1BoxAgreeC7 K K₀ ∧
          (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
          (∃ N : ℕ, 0 < N ∧ ∀ z J k, Θ z J k = Θ z J (k % N) ∧ fL z J k = fL z J (k % N) ∧
            UL z J k = UL z J (k % N)) ∧
          ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
            ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
            i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
              {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)}) ≤ ENNReal.ofReal η :=
  o1c7F_at_of_certS p hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ c₁ K₀
    (lt_of_lt_of_le two_pos hη)
    (o1cert_C7rS_of_one_le p D E c c₁ ARev pRev b₂ (by linarith) K₀)

end PositiveQMetric

#print axioms PositiveQMetric.T18F4O1C7F.toO1C7
#print axioms PositiveQMetric.t18pdc3bWork_iff_lt
#print axioms PositiveQMetric.t18pdc3bWork_iff_fin
#print axioms PositiveQMetric.o1c7F_range_finite
#print axioms PositiveQMetric.o1c7F_exists_period
#print axioms PositiveQMetric.o1c7F_at_of_certS
#print axioms PositiveQMetric.o1c7F_of_certS
#print axioms PositiveQMetric.o1c7F_of_construct
#print axioms PositiveQMetric.o1c7_of_certS'
#print axioms PositiveQMetric.o1c7F_at_of_two_le
