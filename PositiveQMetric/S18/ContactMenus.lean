import PositiveQMetric.S18.Inputs
import PositiveQMetric.S18.MenuNumerics
import PositiveQMetric.S18.CappedDensity

/-!
# SV-18.3: deterministic polynomial rational contact menus

The paragraph after Lemma 13.29, paper text lines 4235–4242 (PDF p. 80):
"At accuracy `δs`, choose successful annuli with radii a fixed power of `δ`
and attach each eligible contact to a rational core vertex. Occupation bounds
make the retained terminal piece and connector cost at most `δs`. There are
polynomially many deterministic annuli. A core-depth cutoff `O(log δ⁻¹)` also
has polynomially many candidate vertices, and its superexponential tail makes
its total failure smaller than any prescribed power of `δ`. Hence each
endpoint collar has a deterministic menu of size at most `Cδ^{-K₀}`."

Fixed-`ζ` version (XR-F10). From the local attachment at one candidate
(`S18LocalCoreAttachmentInput`: Prop. 11.2 / Lemma 12.9, Lemma 13.13 and the
first-good-depth tail of Prop. 3.3) this file proves the simultaneous,
polynomial menu (`exists_polynomial_contact_menus`):

* the deterministic cubical grid of mesh `u = c δ^a` on `{ρ ≤ B}` has at most
  `(2B/c+5)^d δ^{-ad}` centres (`gridIndex_card`, `exists_gridPoint_near`);
* the menu `V_δ` is the union of the local vertex sets at all centres and all
  depths `≤ m_δ = ⌈log δ⁻¹⌉`, of size `≤ C δ^{-K₀}`, `K₀ = ad + C₂ + 1`;
* the superexponential tail gives every exponential rate
  (`superexponential_tail_to_exponential`); at rate `ad+2` the union bound
  over centres costs `≤ C' δ²`; with the occupation failure `ζ/2` the total
  failure is `≤ ζ` for `δ < δ₀`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The cubical grid point `k u`. -/
def gridPoint {d : ℕ} (u : ℝ) (k : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i => (k i : ℝ) * u)

/-- Grid indices in `{-N,…,N}^d`. -/
def gridIndex (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

theorem gridIndex_card (d N : ℕ) : ((gridIndex d N).card : ℝ) = (2 * (N : ℝ) + 1) ^ d := by
  rw [gridIndex, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [this]
  push_cast
  ring

/-- Every point of `{ρ ≤ B}` is within `u/2` of a grid point with index in
`{-N,…,N}^d`, `N = ⌈B/u⌉₊ + 1`. -/
theorem exists_gridPoint_near {d : ℕ} {u B : ℝ} (hu : 0 < u) {x : Space d}
    (hx : cubicalRadius x ≤ B) :
    ∃ k ∈ gridIndex d (⌈B / u⌉₊ + 1), cubicalRadius (x - gridPoint u k) ≤ u / 2 := by
  let k : Fin d → ℤ := fun i => round (x i / u)
  have hxi : ∀ i, |x i| ≤ B := by
    intro i
    have := norm_le_pi_norm (fun j : Fin d => x j) i
    rw [Real.norm_eq_abs] at this
    exact this.trans hx
  refine ⟨k, ?_, ?_⟩
  · rw [gridIndex, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 := abs_sub_round (x i / u)
    have h2 : |x i / u| ≤ B / u := by
      rw [abs_div, abs_of_pos hu]; exact div_le_div_of_nonneg_right (hxi i) hu.le
    have h3 : B / u ≤ (⌈B / u⌉₊ : ℝ) := Nat.le_ceil _
    rw [abs_le] at h1 h2
    constructor
    · have : (-(((⌈B / u⌉₊ + 1 : ℕ) : ℤ) : ℝ)) ≤ (round (x i / u) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    · have : (round (x i / u) : ℝ) ≤ (((⌈B / u⌉₊ + 1 : ℕ) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simp only [gridPoint, PiLp.sub_apply, Real.norm_eq_abs]
    have h1 := abs_sub_round (x i / u)
    have : x i - (round (x i / u) : ℝ) * u = (x i / u - round (x i / u)) * u := by
      field_simp
    rw [this, abs_mul, abs_of_pos hu]
    nlinarith [abs_nonneg (x i / u - round (x i / u))]

/-- The number of grid centres at mesh `c δ^a` is polynomial in `δ`. -/
theorem gridIndex_card_le {d : ℕ} {B c a δ : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (ha : 0 < a)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ((gridIndex d (⌈B / (c * δ ^ a)⌉₊ + 1)).card : ℝ) ≤
      (2 * B / c + 5) ^ d * δ ^ (-(a * d)) := by
  have hu : 0 < c * δ ^ a := mul_pos hc (Real.rpow_pos_of_pos hδ a)
  have hinv : 1 ≤ δ ^ (-a) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
  have hN : 2 * (((⌈B / (c * δ ^ a)⌉₊ + 1 : ℕ)) : ℝ) + 1 ≤ (2 * B / c + 5) * δ ^ (-a) := by
    have h1 : (⌈B / (c * δ ^ a)⌉₊ : ℝ) < B / (c * δ ^ a) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hB hu.le)
    have h2 : B / (c * δ ^ a) = B / c * δ ^ (-a) := by
      rw [Real.rpow_neg hδ.le]; field_simp
    push_cast
    have h3 : 0 ≤ B / c := div_nonneg hB hc.le
    have h4 : (2 * B / c + 5) * δ ^ (-a) = 2 * (B / c * δ ^ (-a)) + 5 * δ ^ (-a) := by ring
    linarith
  rw [gridIndex_card]
  calc (2 * (((⌈B / (c * δ ^ a)⌉₊ + 1 : ℕ)) : ℝ) + 1) ^ d ≤ ((2 * B / c + 5) * δ ^ (-a)) ^ d :=
        pow_le_pow_left₀ (by positivity) hN d
    _ = (2 * B / c + 5) ^ d * δ ^ (-(a * d)) := by
        rw [mul_pow, ← Real.rpow_natCast (δ ^ (-a)), ← Real.rpow_mul hδ.le]
        congr 2
        ring

/-- SV-18.3 (fixed failure tolerance): deterministic polynomial rational
contact menus, conditional on the local core-attachment input. -/
theorem exists_polynomial_contact_menus {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → ExtMetric (Space d))
    (U : Set (Space d)) (s : Ω → ℝ) (Contact : Ω → Space d → Prop)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ ω x, Contact ω x → cubicalRadius x ≤ B)
    (hin : S18LocalCoreAttachmentInput P A U s Contact) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ K₀ Cm δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ ∈ Ioo 0 δ₀, ∃ V : Finset (Fin d → ℚ),
      (V.card : ℝ) ≤ Cm * δ ^ (-K₀) ∧
      P {ω | ¬ ∀ x, Contact ω x → ∃ v ∈ V, RationalAccess (A ω) U x v (δ * s ω)} ≤
        ENNReal.ofReal ζ := by
  classical
  obtain ⟨c, a, C₁, C₂, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hC, hc', hOcc, hcard,
    hatt, htail⟩ := hin ζ hζ
  -- exponential tails at every rate
  let f : ({δ : ℝ // δ ∈ Ioo (0 : ℝ) 1} × Space d) → ℕ → ℝ := fun i m =>
    (P {ω | ¬ ∃ m' ≤ m, ω ∈ Att i.1.1 i.2 m'}).toReal
  have hexp := superexponential_tail_to_exponential f hC hc' (fun i m => htail i.1.1 i.1.2 i.2 m)
  set Aexp : ℝ := a * d + 2 with hAexp
  obtain ⟨CA, hCA, hCAb⟩ := hexp Aexp (by positivity)
  set Cg : ℝ := (2 * B / c + 5) ^ d with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨a * d + (C₂ + 1), Cg * C₁ * Real.exp (C₂ + 1),
    min (1 / 2) (ζ / (2 * Cg * CA + 1)), lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := lt_of_lt_of_le hδ.2 ((min_le_left _ _).trans (by norm_num))
  have hδζ : δ ≤ ζ / (2 * Cg * CA + 1) := hδ.2.le.trans (min_le_right _ _)
  set u : ℝ := c * δ ^ a with hu
  have hu0 : 0 < u := mul_pos hc (Real.rpow_pos_of_pos hδ0 a)
  set G := gridIndex d (⌈B / u⌉₊ + 1) with hG
  set mδ : ℕ := ⌈1 * Real.log δ⁻¹⌉₊ with hmδ
  let V : Finset (Fin d → ℚ) :=
    G.biUnion fun k => (Finset.range (mδ + 1)).biUnion fun m => Vloc (gridPoint u k) m
  refine ⟨V, ?_, ?_⟩
  · -- cardinality
    have hGcard : (G.card : ℝ) ≤ Cg * δ ^ (-(a * d)) := gridIndex_card_le hB0 hc ha hδ0 hδ1
    have hloc : ∀ k m, m ∈ Finset.range (mδ + 1) →
        ((Vloc (gridPoint u k) m).card : ℝ) ≤ C₁ * Real.exp (C₂ * mδ) := by
      intro k m hm
      refine (hcard _ m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁)
      have : (m : ℝ) ≤ mδ := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact mul_le_mul_of_nonneg_left this hC₂
    have hVcard : (V.card : ℝ) ≤ (G.card : ℝ) * ((mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ))) := by
      have h1 : V.card ≤ ∑ k ∈ G, ((Finset.range (mδ + 1)).biUnion
          fun m => Vloc (gridPoint u k) m).card := Finset.card_biUnion_le
      have h2 : ∀ k ∈ G, (((Finset.range (mδ + 1)).biUnion
          fun m => Vloc (gridPoint u k) m).card : ℝ) ≤ (mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ)) := by
        intro k _
        calc (((Finset.range (mδ + 1)).biUnion fun m => Vloc (gridPoint u k) m).card : ℝ)
            ≤ ∑ m ∈ Finset.range (mδ + 1), ((Vloc (gridPoint u k) m).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ Finset.range (mδ + 1), C₁ * Real.exp (C₂ * mδ) :=
              Finset.sum_le_sum fun m hm => hloc k m hm
          _ = (mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (V.card : ℝ) ≤ ∑ k ∈ G, (((Finset.range (mδ + 1)).biUnion
            fun m => Vloc (gridPoint u k) m).card : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ _k ∈ G, ((mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ)) : ℝ) := Finset.sum_le_sum h2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdepth : ((mδ + 1 : ℕ) : ℝ) * Real.exp (C₂ * mδ) ≤
        Real.exp (C₂ + 1) * δ ^ (-(1 * (C₂ + 1))) := by
      have h1 : ((mδ + 1 : ℕ) : ℝ) ≤ Real.exp mδ := by
        push_cast; linarith [Real.add_one_le_exp (mδ : ℝ)]
      have h2 : ((mδ + 1 : ℕ) : ℝ) * Real.exp (C₂ * mδ) ≤ Real.exp ((C₂ + 1) * mδ) := by
        calc ((mδ + 1 : ℕ) : ℝ) * Real.exp (C₂ * mδ) ≤ Real.exp mδ * Real.exp (C₂ * mδ) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp ((C₂ + 1) * mδ) := by rw [← Real.exp_add]; ring_nf
      exact h2.trans (exponential_grid_cutoff_le_rpow hδ0 hδ1 (by norm_num) (by linarith))
    calc (V.card : ℝ) ≤ (G.card : ℝ) * ((mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ))) := hVcard
      _ = (G.card : ℝ) * C₁ * (((mδ + 1 : ℕ) : ℝ) * Real.exp (C₂ * mδ)) := by ring
      _ ≤ (Cg * δ ^ (-(a * d))) * C₁ * (Real.exp (C₂ + 1) * δ ^ (-(1 * (C₂ + 1)))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hGcard hC₁) hdepth (by positivity)
          exact mul_nonneg (mul_nonneg hCg0 (Real.rpow_nonneg hδ0.le _)) hC₁
      _ = Cg * C₁ * Real.exp (C₂ + 1) * δ ^ (-(a * d + (C₂ + 1))) := by
          rw [show -(a * d + (C₂ + 1)) = -(a * d) + -(1 * (C₂ + 1)) by ring,
            Real.rpow_add hδ0]
          ring
  · -- failure probability
    have hincl : {ω | ¬ ∀ x, Contact ω x → ∃ v ∈ V, RationalAccess (A ω) U x v (δ * s ω)} ⊆
        Occᶜ ∪ ⋃ k ∈ G, {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m'} := by
      intro ω hω
      by_contra hnot
      have hOccω : ω ∈ Occ := by
        by_contra h; exact hnot (Or.inl h)
      have hgood : ∀ k ∈ G, ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m' := by
        intro k hk
        by_contra hno
        exact hnot (Or.inr (mem_iUnion₂.mpr ⟨k, hk, hno⟩))
      apply hω
      intro x hx
      obtain ⟨k, hk, hxk⟩ := exists_gridPoint_near hu0 (hB ω x hx)
      obtain ⟨m', hm', hatt'⟩ := hgood k hk
      obtain ⟨v, hv, hacc⟩ := hatt δ (gridPoint u k) m' ω hOccω hatt' x hx
        (hxk.trans (by linarith))
      refine ⟨v, ?_, hacc⟩
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr
        ⟨m', Finset.mem_range.mpr (Nat.lt_succ_of_le hm'), hv⟩⟩
    have htailk : ∀ k ∈ G, P {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m'} ≤
        ENNReal.ofReal (CA * δ ^ (Aexp * 1)) := by
      intro k _
      have h1 := hCAb (⟨δ, hδ0, hδ1⟩, gridPoint u k) mδ
      have h2 := exponential_depth_cutoff_le_rpow hδ0 hδ1 (by norm_num : (0 : ℝ) < 1)
        (by positivity : 0 ≤ Aexp)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      apply ENNReal.ofReal_le_ofReal
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hCA.le)
    have hsum : ∑ _k ∈ G, ENNReal.ofReal (CA * δ ^ (Aexp * 1)) ≤ ENNReal.ofReal (ζ / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hGcard : (G.card : ℝ) ≤ Cg * δ ^ (-(a * d)) := gridIndex_card_le hB0 hc ha hδ0 hδ1
      have hpow : δ ^ (-(a * d)) * δ ^ (Aexp * 1) = δ ^ (2 : ℝ) := by
        rw [← Real.rpow_add hδ0, hAexp]; congr 1; ring
      have hδsq : δ ^ (2 : ℝ) ≤ δ := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith
      have hlhs : (G.card : ℝ) * (CA * δ ^ (Aexp * 1)) ≤ Cg * CA * δ := by
        calc (G.card : ℝ) * (CA * δ ^ (Aexp * 1)) ≤ (Cg * δ ^ (-(a * d))) * (CA * δ ^ (Aexp * 1)) :=
              mul_le_mul_of_nonneg_right hGcard (by positivity)
          _ = Cg * CA * (δ ^ (-(a * d)) * δ ^ (Aexp * 1)) := by ring
          _ = Cg * CA * δ ^ (2 : ℝ) := by rw [hpow]
          _ ≤ Cg * CA * δ := mul_le_mul_of_nonneg_left hδsq (by positivity)
      have hfin : Cg * CA * δ ≤ ζ / 2 := by
        have h1 : (2 * Cg * CA + 1) * δ ≤ ζ := by
          rwa [le_div_iff₀ (by positivity), mul_comm] at hδζ
        nlinarith
      linarith
    calc P {ω | ¬ ∀ x, Contact ω x → ∃ v ∈ V, RationalAccess (A ω) U x v (δ * s ω)}
        ≤ P (Occᶜ ∪ ⋃ k ∈ G, {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m'}) :=
          measure_mono hincl
      _ ≤ P Occᶜ + P (⋃ k ∈ G, {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m'}) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (ζ / 2) + ∑ k ∈ G, P {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m'} :=
          add_le_add hOcc (measure_biUnion_finset_le G _)
      _ ≤ ENNReal.ofReal (ζ / 2) + ∑ _k ∈ G, ENNReal.ofReal (CA * δ ^ (Aexp * 1)) :=
          add_le_add le_rfl (Finset.sum_le_sum htailk)
      _ ≤ ENNReal.ofReal (ζ / 2) + ENNReal.ofReal (ζ / 2) := add_le_add le_rfl hsum
      _ = ENNReal.ofReal ζ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end PositiveQMetric

#print axioms PositiveQMetric.gridIndex_card
#print axioms PositiveQMetric.exists_gridPoint_near
#print axioms PositiveQMetric.gridIndex_card_le
#print axioms PositiveQMetric.exists_polynomial_contact_menus
