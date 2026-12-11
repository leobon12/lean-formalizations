import PositiveQMetric.S18.O1Fin

/-!
# O1-CertS split, version 2: (A1♯), the in-probability robust construction (after AUD-SPLIT)

AUD-SPLIT (`planning/audits/AUD-SPLIT.md`) fails the split's (A1) `O1BuildRobustInput` on three counts:
* zero failure on an explicit event with deterministic `Λ, κ`, which the paper never claims (4148–4149);
* the annular multiplicity `N` fixed before the fixed-pair bounds `Ml` (the paper chooses the gate-access annuli
  last, 4151);
* the marks' unit at a random trial centre, which nothing in the event bounds.

It names the weakest correct form **(A1♯)**: the robust construction in probability, with `Λ, κ` chosen after the
failure probability. This file states (A1♯) exactly in that form, with the failure probability `η` outside, as in
`O1CertSConstructInput`, so that the geometry may depend on it (Lemma 13.28's order: "first choose the number of
trials for the desired failure probability"). It proves the reduction to the certificate input:

* `O1BuildProbInput p D E c c₁ ARev pRev b₂ η K₀` — (A1♯) at failure probability `η`.
* `o1split2_construct : O1BuildProbInput … η K₀ → O1CertSConstructInput … η K₀`. (A2) is `o1fin_holds`; the
  quantitative events (B) are **not needed**.
* `o1split2_construct_all`, and `o1split2_target : O1BuildProbInputAll p → … O1CertInputC7rS …`, the field-4 target,
  through `o1certs_holds_all`.
* `o1split2_prob_of_robust`: the old (A1) with the old (B) gives (A1♯). So (A1♯) is weaker than what the split asked.

**Why not a repaired explicit-event form (A1′).** A zero-failure form with deterministic `Λ` asks for deterministic
Euclidean margins in the realized geometry. `S18/O1Robust.lean` proves that a valid certificate for a Λ-Lipschitz
profile keeps its upper tube at cubical distance `≥ (log(1/λ₊) + log B₋)/(ξΛ)` (in label units) from every point of the
outer-wall slab outside the holes (`o1robust_tube_wall_gap`; the cut walls obey the same bound by the same argument). The paper's cut walls come from lower semicontinuity of `D` at the
protected endpoints (3647–3649: "can be made disjoint with D(O_u, O_v) > a′_R"). No explicit event (inverse modulus,
fixed pairs, annular, Gaussian maxima of units) gives a deterministic size for these neighbourhoods. The marks'
witness `T18D1R4DistWitness` is point-to-point, and the scale event is a lower bound for `E`. So (A1′) would need a new
quantitative cut-slack mechanism that the paper does not have; (A1♯) is the paper's own form (4156–4163).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **(A1♯) The per-realization robust construction, in probability** (AUD-SPLIT's weakest correct form; Lemma 13.28,
4144–4166 with Lemma 13.26's perturbation 4001–4005 and Lemma 13.27's finite prefix 4156–4163). For the failure
probability `η`:
* the geometry first (`θa`, `r₀`, the label offsets `v`, the reserve `ρ'`, the boxes `u`, `θb`, the shift threshold
  `σR`);
* then, for every shift `σ ≥ σR` and mark scale `β > 0`, a bound `Λ` and a tolerance `κ`;
* such that for every capped level `j` and centre `z`, outside outer probability `η`, a realization with a protected
  mark in every box and the scale event has a `Λ`-bounded C7 template every κ-close admissible modification of
  which has a Definition 13.24 certificate at the placement.

This is `O1CertSConstructInput` with "a finite family" replaced by "`Λ`, `κ`"; (A2) `o1fin_holds` turns one into the
other. -/
def O1BuildProbInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η : ℝ)
    (K₀ : T18C7Consts) : Prop :=
  ∃ (θa r₀ : ℝ) (v : ℤ → Space p.d) (ρ' : ℝ) (m : ℕ) (u : Fin m → Space p.d) (θb : ℝ) (σR : ℤ),
    0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧ (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
    0 < ρ' ∧ ρ' < 1 ∧ 0 < θb ∧
    ∀ σ : ℤ, σR ≤ σ → ∀ β : ℝ, 0 < β → ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p (o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j ∩
          o1certsScaleEvent p E c (o1placedCen v u) θb β σ (z + v (j + σ)) z j ∩
          {h | ¬ ∃ τ, O1TplBnd K₀ Λ τ ∧ ∀ τ', O1CertOKC7rS K₀ τ' → O1TplClose K₀ κ τ τ' →
            O1RealCertAt D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
              (o1certPlaceC7S p.ξ.1 c c₁ τ' (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h}) ≤
          ENNReal.ofReal η

/-- (A1♯) for every input of field 4's O1 gate and every failure probability. -/
def O1BuildProbInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η : ℝ, 0 < η → O1BuildProbInput p D E c c₁ ARev pRev b₂ η K₀

/-- **(A1♯) gives the certificate input** at the same failure probability: (A2) (`o1fin_holds`) supplies a finite
κ-net of the Λ-bounded templates, and a robust Λ-bounded template has a certified net member. No quantitative
event is used. -/
theorem o1split2_construct {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η : ℝ}
    {K₀ : T18C7Consts} (H : O1BuildProbInput p D E c c₁ ARev pRev b₂ η K₀) :
    O1CertSConstructInput p D E c c₁ ARev pRev b₂ η K₀ := by
  obtain ⟨θa, r₀, v, ρ', m, u, θb, σR, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, HC⟩ := H
  refine ⟨θa, r₀, v, ρ', m, u, θb, σR, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, fun σ hσ β hβ => ?_⟩
  obtain ⟨Λ, κ, hΛ, hκ, HC2⟩ := HC σ hσ β hβ
  obtain ⟨T, hTfin, hTok, hTnet⟩ := o1fin_holds p.d K₀ Λ κ hΛ hκ
  refine ⟨T, hTfin, hTok, fun j hj z => le_trans (measure_mono ?_) (HC2 j hj z)⟩
  rintro h ⟨hg, hn⟩
  refine ⟨hg, fun ⟨τ, hτ, hrob⟩ => hn ?_⟩
  obtain ⟨k, hk⟩ := hTnet τ hτ
  exact ⟨k, hrob (T k) (hTok k) hk⟩

/-- **(A1♯) for all inputs gives O1-CertS's named hypothesis for all inputs.** -/
theorem o1split2_construct_all (p : Parameters) (H : O1BuildProbInputAll p) :
    O1CertSConstructInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  exact o1split2_construct (H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη)

/-- **(A1♯) gives the field-4 target**: `O1CertInputC7rS` for every input of field 4's O1 gate
(`o1certs_holds_all`). -/
theorem o1split2_target (p : Parameters) (H : O1BuildProbInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1certs_holds_all p (o1split2_construct_all p H)

/-- **(A1♯) is weaker than the failed split**: the split's (A1) `O1BuildRobustInput` and (B) `O1FamilyInput` give
(A1♯) at every `η > 0` (the three event families are charged `η/3` each, as in `o1certs_construct_of_split`). So
(A1♯) asks for no more than the split did. -/
theorem o1split2_prob_of_robust {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ : ℝ}
    {K₀ : T18C7Consts} (HA : O1BuildRobustInput p D E c c₁ ARev pRev b₂ K₀)
    (HB : O1FamilyInput p D E c) {η : ℝ} (hη : 0 < η) :
    O1BuildProbInput p D E c c₁ ARev pRev b₂ η K₀ := by
  obtain ⟨θa, r₀, v, ρ', m, u, θb, σR, Rw, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, hRw, HC⟩ := HA
  obtain ⟨HB1, HB2, HB3⟩ := HB
  have hq : 0 < η / 3 := by positivity
  obtain ⟨ωlo, hω, hinv⟩ := HB1 Rw hRw (η / 3) hq
  refine ⟨θa, r₀, v, ρ', m, u, θb, σR, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, fun σ hσ β hβ => ?_⟩
  obtain ⟨E0, hE0, HC2⟩ := HC σ hσ β hβ ωlo hω
  obtain ⟨a, C₀, H, ha, hC₀, hH, HB3'⟩ := HB3 E0 hE0
  obtain ⟨N, r₁, hr₁, HC3⟩ := HC2 a C₀ H ha hC₀ hH
  obtain ⟨n, menu, hmenu, hdens⟩ := HB3' N Rw r₁ (η / 3) hRw hr₁ hq
  obtain ⟨L, pr, hpr, HC4⟩ := HC3 n menu hmenu
  obtain ⟨Ml, hpair⟩ := HB2 L pr hpr (η / 3) hq
  obtain ⟨Λ, κ, hΛ, hκ, hT0⟩ := HC4 Ml
  refine ⟨Λ, κ, hΛ, hκ, fun j hj z => ?_⟩
  set Mk := o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j
  set Sc := o1certsScaleEvent p E c (o1placedCen v u) θb β σ (z + v (j + σ)) z j
  set I := o1InvModEvent p D E c ωlo Rw (j + σ) (z + v (j + σ))
  set Dn := o1DensEvent p E c a C₀ H n menu E0 N Rw (j + σ) (z + v (j + σ))
  set Pr := ⋂ l, o1PairEvent p E c (pr l).1 (pr l).2.1 (pr l).2.2 (Ml l) (j + σ) (z + v (j + σ))
  set Nc := {h | ¬ ∃ τ, O1TplBnd K₀ Λ τ ∧ ∀ τ', O1CertOKC7rS K₀ τ' → O1TplClose K₀ κ τ τ' →
    O1RealCertAt D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
      (o1certPlaceC7S p.ξ.1 c c₁ τ' (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h}
  calc i11Law p (Mk ∩ Sc ∩ Nc)
      ≤ i11Law p ((Mk ∩ Sc ∩ I ∩ Dn ∩ Pr ∩ Nc) ∪ Iᶜ ∪ Dnᶜ ∪ Prᶜ) := by
        refine measure_mono fun h ⟨⟨hm, hs⟩, hn⟩ => ?_
        by_cases hi : h ∈ I
        · by_cases hd : h ∈ Dn
          · by_cases hp : h ∈ Pr
            · exact Or.inl (Or.inl (Or.inl ⟨⟨⟨⟨⟨hm, hs⟩, hi⟩, hd⟩, hp⟩, hn⟩))
            · exact Or.inr hp
          · exact Or.inl (Or.inr hd)
        · exact Or.inl (Or.inl (Or.inr hi))
    _ ≤ i11Law p (Mk ∩ Sc ∩ I ∩ Dn ∩ Pr ∩ Nc) + i11Law p Iᶜ + i11Law p Dnᶜ + i11Law p Prᶜ := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
        add_le_add (add_le_add (add_le_add (hT0 j hj z).le (hinv (j + σ) (z + v (j + σ))))
          (hdens (j + σ) (z + v (j + σ)))) (hpair (j + σ) (z + v (j + σ)))
    _ = ENNReal.ofReal η := by
        rw [zero_add, ← ENNReal.ofReal_add hq.le hq.le, ← ENNReal.ofReal_add (by positivity) hq.le]
        ring_nf

end PositiveQMetric

#print axioms PositiveQMetric.o1split2_construct
#print axioms PositiveQMetric.o1split2_construct_all
#print axioms PositiveQMetric.o1split2_target
#print axioms PositiveQMetric.o1split2_prob_of_robust
