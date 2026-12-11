import PositiveQMetric.S10.B2_LocalCheap

/-!
# SV-10.4's localized cheap arms: the good event

Packet PR-SV-10-B2 (round 2, redirected). §5's `S05CheapArmsInput` for the localized menu
`s10b2Menu δ σ N` (every cost `L ≥ 0`, `C₀ = k₀`), from

* Lemma 5.4 in source form for each of the `4d` slabs (`S10b2Lemma54Src`, with an explicit
  slack threshold `η₀` and tolerance `ε/2`), and
* §5's cell-oscillation tail (`CellOscillationTailAllInput`, `k₀+1` increments, radius `2·2^{-m}`),

by a union bound over the mesh centers at depth `m + k₀` (`s10b2_eventually_count_gauss`) and
the deterministic `s10b2_cheap_det`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- **Lemma 5.4 in source form for one slab, with an explicit slack threshold** `η₀`: a mesh
fixed before the cost `L`, and for every `L > 0`, `η ∈ (0, η₀]` and tolerance `pe`, good events
of probability `≥ 1 - pe` at all large depths. -/
def S10b2Lemma54Src {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → C(Space d, ℝ)) (H : ℕ → Space d → Ω → ℝ) (xi Qa p₀ : ℝ) (R : ℕ)
    (i₀ : Fin d) (a b alpha eps eta0 : ℝ) : Prop :=
  ∃ Cmesh : ℝ, 0 < Cmesh ∧ ∃ σ : ℕ → ℝ, ∃ N : ℕ → ℕ,
    (∀ m, 0 < σ m ∧ ((boxF (0 : Zd d) (N m)).card : ℝ) ≤ Cmesh * (2 : ℝ) ^ (d * m)) ∧
    ∃ zeta : ℝ, 0 < zeta ∧ ∀ L : ℝ, 0 < L → ∀ eta : ℝ, 0 < eta → eta ≤ eta0 →
      ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m → ∀ n : ℕ, m ≤ n →
        ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, S05Lemma54Good P X H xi Qa p₀ R 2 i₀ a b alpha L eps σ N zeta eta m n ω

set_option maxHeartbeats 1000000 in
/-- **SV-10.4's cheap arms for the localized menu** (Lemmas 5.3–5.4 at `0, e₁`, scale `δ`). -/
theorem s10b2_cheapArms_of_src (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Hc : ℕ → Ω → C(Space d, ℝ)) {xi Qa p₀ : ℝ} {R : ℕ}
    {alpha eps δ eta0 : ℝ} (halpha : 0 ≤ alpha) (heps : 0 < eps) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hsrc : ∀ l : S10b2Slab d, S10b2Lemma54Src P X (fun k x ω => Hc k ω x) xi Qa p₀ R l.2.1
      (s10b2SlabA δ l) (s10b2SlabB δ l) alpha (eps / 2) eta0)
    (hcell : CellOscillationTailAllInput P (fun k x ω => Hc k ω x) univ 2 (s10b2K0 d + 1))
    (hCpos : ∀ eta n, 0 ≤ crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
      (1 - xi * Qa - eta) n) :
    ∃ (σ : S10b2Slab d → ℕ → ℝ) (N : S10b2Slab d → ℕ → ℕ) (Cmesh : S10b2Slab d → ℝ),
      (∀ l m, ((boxF (0 : Zd d) (N l m)).card : ℝ) ≤ Cmesh l * (2 : ℝ) ^ (d * m)) ∧
      (∀ l, 0 < Cmesh l) ∧
      ∀ eta : ℝ, 0 < eta → eta ≤ eta0 → ∀ L : ℝ, 0 ≤ L →
        S05CheapArmsInput P xi alpha eps L Hc X (HigherDimLFPP.cube d) (s10b2Crosses δ)
          (fun n => crossingEnvelope (lowCrossingQuantile P X xi p₀ R) (1 - xi * Qa - eta) n)
          (s10b2Menu δ σ N) (s10b2K0 d) := by
  classical
  haveI : Nonempty (S10b2Slab d) := ⟨(true, ⟨0, hd⟩, true)⟩
  choose Cmesh hCmesh σ N hmesh zeta hzeta hprob using hsrc
  obtain ⟨Aosc, σosc, hA0, hσ0, htail⟩ := hcell
  refine ⟨σ, N, Cmesh, fun l m => (hmesh l m).2, hCmesh, ?_⟩
  intro eta heta hetale L hL a ha
  set k₀ := s10b2K0 d with hk₀
  set κ : ℝ := (Fintype.card (S10b2Slab d) : ℝ) with hκ
  have hκpos : 0 < κ := by rw [hκ]; exact_mod_cast Fintype.card_pos
  have hpe : 0 < a / (2 * κ) := by positivity
  choose Mm hMm using fun l => hprob l (L + 1) (by linarith) eta heta hetale (a / (2 * κ)) hpe
  -- the oscillation count
  set Ctot : ℝ := ((k₀ + 1 : ℕ) : ℝ) * ((∑ l, Cmesh l) * (2 : ℝ) ^ (d * k₀)) with hCtot
  have hCs : 0 < ∑ l, Cmesh l := Finset.sum_pos (fun l _ => hCmesh l) Finset.univ_nonempty
  have hCtot0 : 0 ≤ Ctot := by positivity
  obtain ⟨Mo, hMo⟩ := eventually_atTop.mp
    (s10b2_eventually_count_gauss d hCtot0 (by positivity : 0 < eps / 4) hσ0
      (by positivity : 0 < a / 2) (A := Aosc))
  -- the geometric depth
  obtain ⟨Mg, hMg⟩ := exists_pow_lt_of_lt_one (lt_min (by positivity : 0 < δ / 2)
    (by norm_num : (0 : ℝ) < 1 / 24)) (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨max (max (Finset.univ.sup Mm) Mo) (max Mg (2 * k₀)), fun m n hm hmn => ?_⟩
  have hml : ∀ l, Mm l ≤ m + k₀ := fun l =>
    (((Finset.le_sup (f := Mm) (Finset.mem_univ l)).trans (le_max_left _ _)).trans
      (le_max_left _ _)).trans (hm.trans (Nat.le_add_right _ _))
  have hmo : Mo ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hmg : Mg ≤ m + k₀ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hm).trans (Nat.le_add_right _ _)
  have hm2 : 2 * k₀ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  obtain ⟨hu0, hcount⟩ := hMo m hmo
  set u : ℝ := eps / 4 * m - Aosc with hu
  have hr' : rscale (m + k₀) < min (δ / 2) (1 / 24) := by
    unfold rscale
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmg).trans_lt hMg
  have hrδ : rscale (m + k₀) ≤ δ / 2 := hr'.le.trans (min_le_left _ _)
  have hr12 : 12 * rscale (m + k₀) < 1 / 2 := by
    have := hr'.trans_le (min_le_right _ _); linarith
  choose E hEm hEp hgood using fun l => hMm l (m + k₀) (hml l) n hmn
  -- the oscillation bad set
  let S : S10b2Slab d → Zd d → ℕ → Set Ω := fun l z j =>
    {ω | ∃ x ∈ Metric.ball (latPt (σ l (m + k₀)) z) (2 * rscale m),
      Aosc + u < |Hc (m + j) ω x - Hc m ω (latPt (σ l (m + k₀)) z)|}
  let Bad : Set Ω := ⋃ l ∈ (Finset.univ : Finset (S10b2Slab d)),
    ⋃ z ∈ boxF (0 : Zd d) (N l (m + k₀)), ⋃ j ∈ Finset.range (k₀ + 1), S l z j
  have hS : ∀ l z j, j ∈ Finset.range (k₀ + 1) →
      P.real (S l z j) ≤ 2 * Real.exp (-u ^ 2 / (2 * σosc ^ 2)) := fun l z j hj =>
    htail m _ (mem_univ _) j (Finset.mem_range.mp hj) u hu0
  have hBad : P.real Bad ≤ a / 2 := by
    have h1 : P.real Bad ≤ ∑ l, ∑ z ∈ boxF (0 : Zd d) (N l (m + k₀)),
        ∑ j ∈ Finset.range (k₀ + 1), P.real (S l z j) := by
      refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      exact measureReal_biUnion_finset_le _ _
    have h2 : ∀ l, ∑ z ∈ boxF (0 : Zd d) (N l (m + k₀)),
        ∑ j ∈ Finset.range (k₀ + 1), P.real (S l z j) ≤
        Cmesh l * (2 : ℝ) ^ (d * (m + k₀)) *
          (((k₀ + 1 : ℕ) : ℝ) * (2 * Real.exp (-u ^ 2 / (2 * σosc ^ 2)))) := by
      intro l
      calc ∑ z ∈ boxF (0 : Zd d) (N l (m + k₀)), ∑ j ∈ Finset.range (k₀ + 1), P.real (S l z j)
          ≤ ∑ _z ∈ boxF (0 : Zd d) (N l (m + k₀)), ∑ _j ∈ Finset.range (k₀ + 1),
              2 * Real.exp (-u ^ 2 / (2 * σosc ^ 2)) :=
            Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun j hj => hS l z j hj
        _ = ((boxF (0 : Zd d) (N l (m + k₀))).card : ℝ) *
              (((k₀ + 1 : ℕ) : ℝ) * (2 * Real.exp (-u ^ 2 / (2 * σosc ^ 2)))) := by
            simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := by
            gcongr
            exact (hmesh l (m + k₀)).2
    have h3 : ∑ l, Cmesh l * (2 : ℝ) ^ (d * (m + k₀)) *
          (((k₀ + 1 : ℕ) : ℝ) * (2 * Real.exp (-u ^ 2 / (2 * σosc ^ 2)))) =
        Ctot * (2 : ℝ) ^ (d * m) * (2 * Real.exp (-(eps / 4 * m - Aosc) ^ 2 / (2 * σosc ^ 2))) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hCtot, hu]
      have : (2 : ℝ) ^ (d * (m + k₀)) = (2 : ℝ) ^ (d * k₀) * (2 : ℝ) ^ (d * m) := by
        rw [← pow_add]; ring_nf
      rw [this]; ring
    calc P.real Bad ≤ _ := h1
      _ ≤ _ := Finset.sum_le_sum fun l _ => h2 l
      _ = _ := h3
      _ ≤ a / 2 := hcount
  -- the good event
  refine ⟨(⋂ l, E l) ∩ (toMeasurable P Bad)ᶜ,
    (MeasurableSet.iInter hEm).inter (measurableSet_toMeasurable P Bad).compl, ?_, ?_⟩
  · have hE : P.real (⋂ l, E l)ᶜ ≤ a / 2 := by
      rw [compl_iInter]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc ∑ l, P.real (E l)ᶜ ≤ ∑ _l : S10b2Slab d, a / (2 * κ) :=
            Finset.sum_le_sum fun l _ => by
              rw [probReal_compl_eq_one_sub (hEm l)]; linarith [hEp l]
        _ = κ * (a / (2 * κ)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = a / 2 := by field_simp
    have hT : P.real (toMeasurable P Bad) ≤ a / 2 := by
      rw [Measure.real, measure_toMeasurable]; exact hBad
    have hc : ((⋂ l, E l) ∩ (toMeasurable P Bad)ᶜ)ᶜ = (⋂ l, E l)ᶜ ∪ toMeasurable P Bad := by
      rw [compl_inter, compl_compl]
    have hle := measureReal_union_le (μ := P) (⋂ l, E l)ᶜ (toMeasurable P Bad)
    rw [← hc, probReal_compl_eq_one_sub ((MeasurableSet.iInter hEm).inter
      (measurableSet_toMeasurable P Bad).compl)] at hle
    linarith
  · intro ω hω γ x y hCr hγpc hγU hcost
    have hωE : ∀ l, ω ∈ E l := mem_iInter.mp hω.1
    have hωB : ω ∉ Bad := fun h => hω.2 (subset_toMeasurable P Bad h)
    have hosc : ∀ l : S10b2Slab d, ∀ z ∈ boxF (0 : Zd d) (N l (m + k₀)), ∀ j ≤ k₀,
        ∀ x ∈ Metric.ball (latPt (σ l (m + k₀)) z) (2 * rscale m),
          |Hc (m + j) ω x - Hc m ω (latPt (σ l (m + k₀)) z)| ≤ eps / 4 * m := by
      intro l z hz j hj x hx
      by_contra hno
      push Not at hno
      apply hωB
      simp only [Bad, mem_iUnion]
      exact ⟨l, Finset.mem_univ _, z, hz, j, Finset.mem_range.mpr (by omega), x, hx,
        by simp only [hu]; linarith⟩
    have hcost' : weightedLength xi (X n ω) γ ≤
        ENNReal.ofReal ((L + 1) * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
          (1 - xi * Qa - eta) n) :=
      hcost.trans (ENNReal.ofReal_le_ofReal (by nlinarith [hCpos eta n]))
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hbud : eps / 2 * ((m + k₀ : ℕ) : ℝ) + eps / 4 * m ≤ eps * m := by
      have h2 : (2 * k₀ : ℝ) ≤ m := by exact_mod_cast hm2
      push_cast
      nlinarith
    exact s10b2_cheap_det hd (Hc := Hc) halpha hmn (by positivity) hbud hδ0 hδ1 hrδ hr12
      (fun l => hgood l ω (hωE l)) hosc γ x y hCr hγpc hγU hcost'

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_cheapArms_of_src
