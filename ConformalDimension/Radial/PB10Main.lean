import ConformalDimension.Radial.PB10Past
import ConformalDimension.Radial.PB10Geometry

/-!
# Proposition B9.1: the envelope bounds (packet PB10)

The proof of `EnvelopeStatement` (PB-IF) from `MarksBufferedStatement` (Lemma B8.1, an explicit hypothesis; PB9):

* (a) `envelopeCount`: blueprint B §B9 (a). For `R(v₀ + jℓ) > e^{εℓ}` either the past part
  `e^{−ξjℓ}R(v₀) > e^{εℓ}/2` (then `R(v₀) > e^{ξδnℓ/2}/2` if `≥ δn/2` indices are past-bad; Markov with
  `q = max(2, 2B/(ξδ))`, `palm_envR_gt_le`) or the now part exceeds `e^{εℓ}/2`; at least `δn/2` now-bad indices
  give an admissible configuration (`exists_cfg`), and Lemma B8.1 (`c₀ = 1/a₀`, `c₁ = v = 1`,
  `C₂ = 2 + 1/(a₀c')`, `B' = (B + 1)/(a₀c')`) with the configuration sum (`sum_cfg_le`) bounds that probability by
  `(1 + C)^n e^{−(B'a₀ℓ − log 2)c'n} ≤ e^{−Bnℓ}` (`a₀ = ε/4`, `c' = δ/(εC₆)`, `C₆ = 10/ε + 8c₅`,
  `c₅ = max(1, 2/ξ)`, `ℓ ≥ L₀`).
* (b) `envelopeGeometry` (file `PB10Geometry`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB10

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Configurations: values of the heights -/

theorem cfgA_of_mem {n : ℕ} {μ : Fin n → ℕ} {a₀ ℓ : ℝ} {i : ℕ} (hi : i < n) :
    cfgA a₀ ℓ μ i = a₀ * ℓ * μ ⟨i, hi⟩ := by
  simp [cfgA, cfgExt, hi]

theorem cfgA_nonneg {n : ℕ} (μ : Fin n → ℕ) {a₀ ℓ : ℝ} (ha₀ : 0 ≤ a₀) (hℓ : 0 ≤ ℓ) (i : ℕ) :
    0 ≤ cfgA a₀ ℓ μ i := by
  unfold cfgA; positivity

/-! ### The now part -/

/-- **Now part** (blueprint B §B9 (a)): Lemma B8.1 at the admissible configurations and the configuration sum. -/
theorem palm_now_le [NeZero d] {ξ a γ : ℝ} {L : DistRd d → ContMetric d} (hξ : 0 < ξ)
    {ε δ ℓ c₅ A₀ C B' C₂ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) (hc₅1 : 1 ≤ c₅) (hc₅ξ : 2 / ξ ≤ c₅)
    (hsize : ξ * ℓ * Real.exp (ε * ℓ / 2) / (1 - Real.exp (-(ξ / 2 * ℓ))) ≤ Real.exp (ε * ℓ) / 2)
    (hA₀ : A₀ ≤ ε / 4 * ℓ) (hC : 0 ≤ C) (hβ' : 0 ≤ B' * (ε / 4 * ℓ) - Real.log 2) (hC₂ : 2 ≤ C₂)
    (n : ℕ) (hrange : (n : ℝ) * ℓ ≤ (C₂ - 2) * (ε / 4 * ℓ * (δ * n / (ε * (10 / ε + 8 * c₅)))))
    (hB8 : ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
        (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ 1 / (ε / 4) * A i) → (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + 1 * A i ≤ b j - 1 * A j ∨ c j + 1 * A j ≤ b i - 1 * A i) →
        (∀ i ∈ S, u₀ ≤ b i - 1 * A i ∧ c i + 1 * A i ≤ u₀ + U) →
        U ≤ C₂ * ∑ i ∈ S, A i →
        palmLaw d a ξ (Field.residualLaw d)
            {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
              ENNReal.ofReal (Real.exp (1 * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} ≤
          ENNReal.ofReal (C ^ S.card * Real.exp (-(B' * ∑ i ∈ S, A i))))
    (v₀ : ℝ) :
    palmLaw d a ξ (Field.residualLaw d)
        {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
            nowPart ξ (fun w => Marks.envMark L a γ ξ (tClock ξ a ω w) ω) v₀ (v₀ + j * ℓ)).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-((B' * (ε / 4 * ℓ) - Real.log 2) * (δ * n / (ε * (10 / ε + 8 * c₅))))) *
        (1 + C) ^ n) := by
  classical
  set P := palmLaw d a ξ (Field.residualLaw d) with hP
  set a₀ := ε / 4 with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  set m₀ := δ * n / (ε * (10 / ε + 8 * c₅)) with hm₀
  set Adm := (Fintype.piFinset fun _ : Fin n => Finset.range (⌊2 + 2 * ξ * n / ε⌋₊ + 1)).filter
    (CfgAdm a₀ ℓ v₀ m₀) with hAdm
  set Ev : (Fin n → ℕ) → Set (envSpace d) := fun μ => {ω | ∀ i ∈ cfgSupp μ,
    ∃ u ∈ Icc (v₀ + (i : ℝ) * ℓ) (v₀ + ((i : ℝ) + 1) * ℓ),
      ENNReal.ofReal (Real.exp (1 * cfgA a₀ ℓ μ i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} with hEv
  have hsub : {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
      nowPart ξ (fun w => Marks.envMark L a γ ξ (tClock ξ a ω w) ω) v₀ (v₀ + j * ℓ)).card : ℝ)} ⊆
        ⋃ μ ∈ Adm, Ev μ := by
    intro ω hω
    obtain ⟨μ, hμN, hadm, hwit⟩ := exists_cfg hξ hε hℓ hc₅1 hc₅ξ hsize
      (fun w => Marks.envMark L a γ ξ (tClock ξ a ω w) ω) v₀ hω
    refine mem_iUnion₂.2 ⟨μ, Finset.mem_filter.2 ⟨hμN, hadm⟩, ?_⟩
    intro i hi
    obtain ⟨u, hu, hlt⟩ := hwit i hi
    exact ⟨u, hu, by rwa [one_mul]⟩
  have hev : ∀ μ ∈ Adm, P (Ev μ) ≤ ENNReal.ofReal (C ^ (Finset.univ.filter fun k => 0 < μ k).card *
      Real.exp (-(B' * a₀ * ℓ * ∑ k, (μ k : ℝ)))) := by
    intro μ hμ
    obtain ⟨hsep, hmass⟩ := (Finset.mem_filter.1 hμ).2
    have hA0 : ∀ i, 0 ≤ cfgA a₀ ℓ μ i := cfgA_nonneg μ ha₀0.le hℓ.le
    have hAge : ∀ i ∈ cfgSupp μ, a₀ * ℓ ≤ cfgA a₀ ℓ μ i := by
      intro i hi
      obtain ⟨hin, hpos⟩ := mem_cfgSupp.1 hi
      rw [cfgA_of_mem hin]
      have : (1 : ℝ) ≤ μ ⟨i, hin⟩ := by exact_mod_cast hpos
      exact le_mul_of_one_le_right (by positivity) this
    have hAle : ∀ i ∈ cfgSupp μ, cfgA a₀ ℓ μ i ≤ ∑ j ∈ cfgSupp μ, cfgA a₀ ℓ μ j := fun i hi =>
      Finset.single_le_sum (fun j _ => hA0 j) hi
    have hsumA : ∑ j ∈ cfgSupp μ, cfgA a₀ ℓ μ j = a₀ * ℓ * ∑ k, (μ k : ℝ) := sum_cfgA μ a₀ ℓ
    have h := hB8 (cfgSupp μ) (fun i => v₀ + (i : ℝ) * ℓ) (fun i => v₀ + ((i : ℝ) + 1) * ℓ) (cfgA a₀ ℓ μ)
      (v₀ - ∑ j ∈ cfgSupp μ, cfgA a₀ ℓ μ j) (n * ℓ + 2 * ∑ j ∈ cfgSupp μ, cfgA a₀ ℓ μ j)
      (fun i _ => by linarith)
      (fun i hi => by
        have := hAge i hi
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ha₀0]
        nlinarith)
      (fun i hi => le_trans (by nlinarith) (hAge i hi))
      (fun i hi j hj hij => by simp only [one_mul]; exact hsep i hi j hj hij)
      (fun i hi => by
        have hin := (mem_cfgSupp.1 hi).1
        have h1 := hAle i hi
        have h2 := hA0 i
        have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hin
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        simp only [one_mul]
        constructor <;> nlinarith)
      (by
        rw [hsumA]
        have : (C₂ - 2) * (a₀ * ℓ * m₀) ≤ (C₂ - 2) * (a₀ * ℓ * ∑ k, (μ k : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (by positivity)) (by linarith)
        nlinarith)
    have hEvμ : Ev μ = {ω | ∀ i ∈ cfgSupp μ, ∃ u ∈ Icc (v₀ + (i : ℝ) * ℓ) (v₀ + ((i : ℝ) + 1) * ℓ),
        ENNReal.ofReal (Real.exp (1 * cfgA a₀ ℓ μ i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} := rfl
    rw [hEvμ]
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [card_cfgSupp, hsumA]
    ring_nf
  have hsum_le : ∑ μ ∈ Adm, C ^ (Finset.univ.filter fun k => 0 < μ k).card *
      Real.exp (-(B' * a₀ * ℓ * ∑ k, (μ k : ℝ))) ≤
        Real.exp (-((B' * (ε / 4 * ℓ) - Real.log 2) * m₀)) * (1 + C) ^ n := by
    have hsub' : Adm ⊆ (Fintype.piFinset fun _ : Fin n => Finset.range (⌊2 + 2 * ξ * n / ε⌋₊ + 1)).filter
        (fun μ => m₀ ≤ ∑ k, (μ k : ℝ)) := by
      intro μ hμ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hμ
      exact Finset.mem_filter.2 ⟨h1, h2.2⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun μ _ _ => by positivity) ?_
    have h := sum_cfg_le (n := n) (N := ⌊2 + 2 * ξ * n / ε⌋₊ + 1) (m₀ := m₀) hC hβ'
      (β := B' * a₀ * ℓ) (by rw [ha₀]; linarith)
    refine le_trans (le_of_eq ?_) h
    rfl
  calc P {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
        nowPart ξ (fun w => Marks.envMark L a γ ξ (tClock ξ a ω w) ω) v₀ (v₀ + j * ℓ)).card : ℝ)}
      ≤ P (⋃ μ ∈ Adm, Ev μ) := measure_mono hsub
    _ ≤ ∑ μ ∈ Adm, P (Ev μ) := measure_biUnion_finset_le Adm Ev
    _ ≤ ∑ μ ∈ Adm, ENNReal.ofReal (C ^ (Finset.univ.filter fun k => 0 < μ k).card *
          Real.exp (-(B' * a₀ * ℓ * ∑ k, (μ k : ℝ)))) := Finset.sum_le_sum hev
    _ = ENNReal.ofReal (∑ μ ∈ Adm, C ^ (Finset.univ.filter fun k => 0 < μ k).card *
          Real.exp (-(B' * a₀ * ℓ * ∑ k, (μ k : ℝ)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun μ _ => by positivity).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum_le

/-! ### The pathwise past/now split of the count -/

/-- **Past/now split** (blueprint B §B9 (a)): if at least `δn` indices `1 ≤ j ≤ n` have `R(v₀ + jℓ) > e^{εℓ}`, then
either `R(v₀) > e^{ξδnℓ/2}/2` (at least `δn/2` past-bad indices, the largest one is `≥ δn/2`) or at least `δn/2`
indices have a now part above `e^{εℓ}/2`. -/
theorem count_split {ξ ε δ ℓ : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) (hδ : 0 < δ) (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n)
    (g : ℝ → ℝ≥0∞) (v₀ : ℝ)
    (h : δ * n ≤ (((Finset.Icc 1 n).filter fun j : ℕ =>
      ENNReal.ofReal (Real.exp (ε * ℓ)) < envRg ξ g (v₀ + j * ℓ)).card : ℝ)) :
    ENNReal.ofReal (Real.exp (ξ * δ * n * ℓ / 2) / 2) < envRg ξ g v₀ ∨
      δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * ℓ) / 2) < nowPart ξ g v₀ (v₀ + j * ℓ)).card : ℝ) := by
  classical
  have hdec : ∀ j : ℕ, envRg ξ g (v₀ + j * ℓ) =
      ENNReal.ofReal (Real.exp (-(ξ * (j * ℓ)))) * envRg ξ g v₀ + nowPart ξ g v₀ (v₀ + j * ℓ) :=
    fun j => envRg_add ξ g v₀ (by positivity)
  have hsplit : ((Finset.Icc 1 n).filter fun j : ℕ =>
      ENNReal.ofReal (Real.exp (ε * ℓ)) < envRg ξ g (v₀ + j * ℓ)) ⊆
      ((Finset.Icc 1 n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * ℓ) / 2) < ENNReal.ofReal (Real.exp (-(ξ * (j * ℓ)))) * envRg ξ g v₀) ∪
      ((Finset.Icc 1 n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * ℓ) / 2) < nowPart ξ g v₀ (v₀ + j * ℓ)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    have h1 := hcon.1 hj.1
    have h2 := hcon.2 hj.1
    have hhalf : ENNReal.ofReal (Real.exp (ε * ℓ) / 2) + ENNReal.ofReal (Real.exp (ε * ℓ) / 2) =
        ENNReal.ofReal (Real.exp (ε * ℓ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have h3 := hj.2
    rw [hdec j] at h3
    exact absurd (lt_of_lt_of_le h3 (hhalf ▸ add_le_add h1 h2)) (lt_irrefl _)
  have hcard := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have hcard' : δ * n ≤ (((Finset.Icc 1 n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * ℓ) / 2) < ENNReal.ofReal (Real.exp (-(ξ * (j * ℓ)))) * envRg ξ g v₀).card : ℝ) +
      (((Finset.Icc 1 n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * ℓ) / 2) < nowPart ξ g v₀ (v₀ + j * ℓ)).card : ℝ) := by
    refine h.trans ?_
    exact_mod_cast hcard
  by_cases hTn : δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ =>
      ENNReal.ofReal (Real.exp (ε * ℓ) / 2) < nowPart ξ g v₀ (v₀ + j * ℓ)).card : ℝ)
  · exact Or.inr hTn
  left
  push Not at hTn
  obtain ⟨Tp, hTp⟩ : ∃ Tp : Finset ℕ, Tp = (Finset.Icc 1 n).filter fun j : ℕ =>
      ENNReal.ofReal (Real.exp (ε * ℓ) / 2) < ENNReal.ofReal (Real.exp (-(ξ * (j * ℓ)))) * envRg ξ g v₀ :=
    ⟨_, rfl⟩
  rw [← hTp] at hcard'
  have hTpbig : δ * n / 2 ≤ (Tp.card : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (Tp.card : ℝ) := lt_of_lt_of_le (by positivity) hTpbig
  have hne : Tp.Nonempty := Finset.card_pos.1 (by exact_mod_cast hpos)
  obtain ⟨j, hj⟩ : ∃ j, j = Tp.max' hne := ⟨_, rfl⟩
  have hjT : j ∈ Tp := hj ▸ Tp.max'_mem hne
  have hcardj : (Tp.card : ℝ) ≤ j := by
    have hsub : Tp ⊆ Finset.Icc 1 j := fun i hi => by
      rw [hTp] at hi
      refine Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).1, ?_⟩
      rw [hj]
      exact Tp.le_max' i (hTp ▸ hi)
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hjδ : δ * n / 2 ≤ (j : ℝ) := hTpbig.trans hcardj
  have hjlt : ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
      ENNReal.ofReal (Real.exp (-(ξ * (j * ℓ)))) * envRg ξ g v₀ := by
    rw [hTp] at hjT; exact (Finset.mem_filter.1 hjT).2
  have hE0 : ENNReal.ofReal (Real.exp (ξ * (j * ℓ))) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hEinv : ENNReal.ofReal (Real.exp (ξ * (j * ℓ))) * ENNReal.ofReal (Real.exp (-(ξ * (j * ℓ)))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have h1 : ENNReal.ofReal (Real.exp (ξ * (j * ℓ))) * ENNReal.ofReal (Real.exp (ε * ℓ) / 2) < envRg ξ g v₀ := by
    have := (ENNReal.mul_lt_mul_iff_right hE0 ENNReal.ofReal_ne_top).2 hjlt
    rwa [← mul_assoc (ENNReal.ofReal (Real.exp (ξ * (j * ℓ)))), hEinv, one_mul] at this
  refine lt_of_le_of_lt ?_ h1
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hjℓ : ξ * δ * n * ℓ / 2 ≤ ξ * (j * ℓ) := by
    have := mul_le_mul_of_nonneg_left hjδ (show 0 ≤ ξ * ℓ by positivity)
    nlinarith
  have he1 : Real.exp (ξ * δ * n * ℓ / 2) ≤ Real.exp (ξ * (j * ℓ)) := Real.exp_le_exp.2 hjℓ
  have he2 : 1 ≤ Real.exp (ε * ℓ) := Real.one_le_exp (by positivity)
  have := mul_le_mul he1 he2 zero_le_one (Real.exp_pos _).le
  rw [mul_one] at this
  linarith

/-! ### Elementary inequalities for the constants -/

/-- The witness threshold holds for large `ℓ`: `ξℓe^{εℓ/2}/(1 − e^{−ξℓ/2}) ≤ e^{εℓ}/2` when
`ℓ ≥ 2 log 2/ξ` and `ℓ ≥ 32ξ/ε²`. -/
theorem size_of_large {ξ ε ℓ : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) (h1 : 2 * Real.log 2 / ξ ≤ ℓ)
    (h2 : 32 * ξ / ε ^ 2 ≤ ℓ) :
    ξ * ℓ * Real.exp (ε * ℓ / 2) / (1 - Real.exp (-(ξ / 2 * ℓ))) ≤ Real.exp (ε * ℓ) / 2 := by
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by positivity) h2
  have he : Real.exp (-(ξ / 2 * ℓ)) ≤ 1 / 2 := by
    have hlog : Real.log 2 ≤ ξ / 2 * ℓ := by
      rw [div_le_iff₀ hξ] at h1; linarith
    calc Real.exp (-(ξ / 2 * ℓ)) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hden : 1 / 2 ≤ 1 - Real.exp (-(ξ / 2 * ℓ)) := by linarith
  have hE := Real.exp_pos (ε * ℓ / 2)
  have hquad := Real.quadratic_le_exp_of_nonneg (show 0 ≤ ε * ℓ / 2 by positivity)
  have h4 : 4 * ξ * ℓ ≤ Real.exp (ε * ℓ / 2) := by
    have h3 : 4 * ξ ≤ ε ^ 2 * ℓ / 8 := by
      rw [div_le_iff₀ (by positivity)] at h2
      nlinarith
    have h5 : ε ^ 2 * ℓ ^ 2 / 8 ≤ Real.exp (ε * ℓ / 2) := by nlinarith [hquad]
    nlinarith
  calc ξ * ℓ * Real.exp (ε * ℓ / 2) / (1 - Real.exp (-(ξ / 2 * ℓ)))
      ≤ ξ * ℓ * Real.exp (ε * ℓ / 2) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 2 * ξ * ℓ * Real.exp (ε * ℓ / 2) := by ring
    _ ≤ Real.exp (ε * ℓ / 2) / 2 * Real.exp (ε * ℓ / 2) := by nlinarith
    _ = Real.exp (ε * ℓ) / 2 := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring

/-- The final count: `e^{−(B'a₀ℓ − log 2)c'n}(1 + C)^n ≤ e^{−Bnℓ}` when `B'a₀c' = B + 1` and
`ℓ ≥ log(1 + C) + c' log 2`. -/
theorem now_final {B C c' ℓ a₀ B' : ℝ} (n : ℕ) (hC : 0 ≤ C) (hB' : B' * a₀ * c' = B + 1)
    (hℓ : Real.log (1 + C) + c' * Real.log 2 ≤ ℓ) :
    Real.exp (-((B' * (a₀ * ℓ) - Real.log 2) * (c' * n))) * (1 + C) ^ n ≤ Real.exp (-(B * n * ℓ)) := by
  have hC1 : 0 < 1 + C := by linarith
  rw [← Real.exp_log hC1, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : (B' * (a₀ * ℓ) - Real.log 2) * (c' * n) = (B + 1) * ℓ * n - c' * n * Real.log 2 := by
    rw [← hB']; ring
  rw [e]
  nlinarith

/-- Markov bound in closed form: `K / ((e^x/2)^q) ≤ 2^q K e^{−y}` when `y ≤ qx`. -/
theorem div_ofReal_rpow_le {K : ℝ≥0∞} (hK : K ≠ ⊤) {x q y : ℝ} (hy : y ≤ q * x) :
    K / ENNReal.ofReal ((Real.exp x / 2) ^ q) ≤ ENNReal.ofReal (2 ^ q * K.toReal * Real.exp (-y)) := by
  have hcq : (Real.exp x / 2) ^ q = Real.exp (q * x) / 2 ^ q := by
    rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul, mul_comm]
  have hcq0 : 0 < (Real.exp x / 2) ^ q := Real.rpow_pos_of_pos (by positivity) q
  have h2q : 0 < (2 : ℝ) ^ q := by positivity
  have hk0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hcq0]
  conv_lhs => rw [← ENNReal.ofReal_toReal hK]
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hcq0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hcq, inv_div]
  have he : Real.exp (-(q * x)) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
  have e : 2 ^ q / Real.exp (q * x) = 2 ^ q * Real.exp (-(q * x)) := by
    rw [Real.exp_neg, div_eq_mul_inv]
  rw [e]
  calc 2 ^ q * Real.exp (-(q * x)) * K.toReal = 2 ^ q * K.toReal * Real.exp (-(q * x)) := by ring
    _ ≤ 2 ^ q * K.toReal * Real.exp (-y) := mul_le_mul_of_nonneg_left he (mul_nonneg h2q.le hk0)

/-! ### Proposition B9.1 (a) -/

end PB10

open HigherDimLQGMetric PB10
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Proposition B9.1 (a)** (`EnvelopeCountStatement`, the simultaneous envelope bound (4.8)) from Lemma B8.1. -/
theorem envelopeCount [NeZero d] {ξ Q a γ : ℝ} {D L : DistRd d → ContMetric d}
    (hS : RadialSetting d ξ Q a γ D L) (hMB : MarksBufferedStatement d ξ a γ L) :
    EnvelopeCountStatement d ξ a γ L := by
  intro ε δ B hε hδ hB
  have hξ := hS.xi_pos
  have ha := hS.a_pos
  have hLm := hS.covariant.measurable
  have hQ : 0 ≤ Q := by have := hS.a_add_gamma; have := hS.gamma_pos; linarith
  -- constants
  set a₀ := ε / 4 with ha₀
  set c₅ := max 1 (2 / ξ) with hc₅
  set C₆ := 10 / ε + 8 * c₅ with hC₆
  set c' := δ / (ε * C₆) with hc'
  set C₂ := 2 + 1 / (a₀ * c') with hC₂
  set B' := (B + 1) / (a₀ * c') with hB'
  have ha₀0 : 0 < a₀ := by positivity
  have hc₅1 : 1 ≤ c₅ := le_max_left _ _
  have hc₅ξ : 2 / ξ ≤ c₅ := le_max_right _ _
  have hC₆0 : 0 < C₆ := by positivity
  have hc'0 : 0 < c' := by positivity
  have hB'eq : B' * a₀ * c' = B + 1 := by rw [hB']; field_simp
  have hC₂2 : 2 ≤ C₂ := by
    have : 0 ≤ 1 / (a₀ * c') := by positivity
    linarith
  obtain ⟨A₀, C, hA₀, hC, hB8⟩ := hMB (1 / a₀) 1 1 C₂ B' (by positivity) one_pos one_pos (by linarith)
    (by positivity)
  -- moments for the past part
  set q := max 2 (2 * B / (ξ * δ)) with hq
  have hq1 : 1 < q := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hqB : B ≤ q * (ξ * δ) / 2 := by
    have := le_max_right 2 (2 * B / (ξ * δ))
    rw [← hq, div_le_iff₀ (by positivity)] at this
    linarith
  set K := ∫⁻ ω, Marks.envMark L a γ ξ 0 ω ^ q ∂(palmLaw d a ξ (Field.residualLaw d)) with hK
  have hKfin : K < ⊤ :=
    Marks.lintegral_envMark_zero_rpow_lt_top hS.two_le hξ hQ hS.covariant hS.strong ha γ hq1.le
  set L₀ := max (max (A₀ / a₀) (Real.log (1 + C) + c' * Real.log 2))
    (max (2 * Real.log 2 / ξ) (32 * ξ / ε ^ 2)) with hL₀
  refine ⟨max L₀ 1, 2 ^ q * K.toReal + 1, by positivity, by positivity, ?_⟩
  intro ℓ hℓ n hn v₀
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hL₀ℓ : L₀ ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓA : A₀ / a₀ ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL₀ℓ
  have hℓC : Real.log (1 + C) + c' * Real.log 2 ≤ ℓ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL₀ℓ
  have hℓ2 : 2 * Real.log 2 / ξ ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL₀ℓ
  have hℓ3 : 32 * ξ / ε ^ 2 ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL₀ℓ
  have hsize := size_of_large hξ hε hℓ2 hℓ3
  have hA₀ℓ : A₀ ≤ ε / 4 * ℓ := by rw [div_le_iff₀ ha₀0, ha₀] at hℓA; linarith
  have hlog1 : 0 ≤ Real.log (1 + C) := Real.log_nonneg (by linarith)
  have hβ' : 0 ≤ B' * (ε / 4 * ℓ) - Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : c' * Real.log 2 ≤ ℓ := by linarith
    have h2 : B' * (a₀ * ℓ) = (B + 1) * ℓ / c' := by
      rw [← hB'eq]; field_simp
    rw [← ha₀, h2, le_sub_iff_add_le, zero_add, le_div_iff₀ hc'0]
    nlinarith
  have hm₀ : δ * n / (ε * (10 / ε + 8 * c₅)) = c' * n := by rw [hc', hC₆]; ring
  have hrange : (n : ℝ) * ℓ ≤ (C₂ - 2) * (ε / 4 * ℓ * (δ * n / (ε * (10 / ε + 8 * c₅)))) := by
    have e : (C₂ - 2) * (a₀ * ℓ * (c' * n)) = n * ℓ := by
      rw [hC₂]; field_simp; ring
    rw [hm₀, ← ha₀, e]
  have hnow := palm_now_le hξ hε hℓ0 hc₅1 hc₅ξ hsize hA₀ℓ hC hβ' hC₂2 n hrange hB8 v₀
  rw [hm₀] at hnow
  have hnow' := hnow.trans (ENNReal.ofReal_le_ofReal (now_final (a₀ := ε / 4) n hC hB'eq hℓC))
  -- the past part
  set cP := Real.exp (ξ * δ * n * ℓ / 2) / 2 with hcP
  have hcP0 : 0 < cP := by positivity
  have hpast := palm_envR_gt_le (γ := γ) hLm hξ ha hq1 v₀ hcP0
  have hqx : B * n * ℓ ≤ q * (ξ * δ * n * ℓ / 2) := by
    have hn0 : (0 : ℝ) ≤ n * ℓ := by positivity
    have := mul_le_mul_of_nonneg_right hqB hn0
    nlinarith
  have hpast' : palmLaw d a ξ (Field.residualLaw d) {ω | ENNReal.ofReal cP < envR L a γ ξ ω v₀} ≤
      ENNReal.ofReal (2 ^ q * K.toReal * Real.exp (-(B * n * ℓ))) :=
    hpast.trans (div_ofReal_rpow_le hKfin.ne hqx)
  -- the inclusion
  have hincl : {ω | δ * n ≤ (((Finset.Icc 1 n).filter fun j : ℕ =>
      ENNReal.ofReal (Real.exp (ε * ℓ)) < envR L a γ ξ ω (v₀ + j * ℓ)).card : ℝ)} ⊆
      {ω | ENNReal.ofReal cP < envR L a γ ξ ω v₀} ∪
        {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
          nowPart ξ (fun w => Marks.envMark L a γ ξ (tClock ξ a ω w) ω) v₀ (v₀ + j * ℓ)).card : ℝ)} := by
    intro ω hω
    exact count_split hξ hε hδ hℓ0 hn (fun w => Marks.envMark L a γ ξ (tClock ξ a ω w) ω) v₀ hω
  calc palmLaw d a ξ (Field.residualLaw d) {ω | δ * n ≤ (((Finset.Icc 1 n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * ℓ)) < envR L a γ ξ ω (v₀ + j * ℓ)).card : ℝ)}
      ≤ palmLaw d a ξ (Field.residualLaw d) ({ω | ENNReal.ofReal cP < envR L a γ ξ ω v₀} ∪
        {ω | δ * n / 2 ≤ (((Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * ℓ) / 2) <
          nowPart ξ (fun w => Marks.envMark L a γ ξ (tClock ξ a ω w) ω) v₀ (v₀ + j * ℓ)).card : ℝ)}) :=
        measure_mono hincl
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 ^ q * K.toReal * Real.exp (-(B * n * ℓ))) +
          ENNReal.ofReal (Real.exp (-(B * n * ℓ))) := add_le_add hpast' hnow'
    _ = ENNReal.ofReal ((2 ^ q * K.toReal + 1) * Real.exp (-(B * n * ℓ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- **Proposition B9.1** (`EnvelopeStatement`): (a) from Lemma B8.1 (`MarksBufferedStatement`, explicit hypothesis),
(b) pathwise (no use of `hMB`). -/
theorem envelope [NeZero d] {ξ Q a γ : ℝ} {D L : DistRd d → ContMetric d}
    (hS : RadialSetting d ξ Q a γ D L) (hMB : MarksBufferedStatement d ξ a γ L) :
    EnvelopeStatement d ξ a γ L :=
  ⟨envelopeCount hS hMB, envelopeGeometry hS⟩

end ConformalDimension.Radial
