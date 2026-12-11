import PositiveQMetric.S20.B_Inputs
import SupercriticalConformalCovariance.BiLip.WeylCmp

/-!
# SV-20.23: countable nonnegative profiles with support reserves

Proposition 13.42, paper p. 94, lines 4945–4956. Reuse the countable
smooth family of SV-17.18 and apply a smooth positive lower cutoff.
This gives approximation from below on the whole ambient Euclidean
space, with the closed support inside the old open positive support.
No metric, field or path hypotheses enter the approximation theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S20

/-- A smooth positive cutoff below `u-δ` when it is nonzero. -/
def pureCut (δ u : ℝ) : ℝ :=
  (u - δ) * Real.smoothTransition ((u - δ) / δ)

theorem pureCut_zero {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ δ) :
    pureCut δ u = 0 := by
  rw [pureCut, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hδ.le), mul_zero]

theorem pureCut_nonneg {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : 0 ≤ pureCut δ u := by
  by_cases hu : u ≤ δ
  · rw [pureCut_zero hδ hu]
  · exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge hu))
      (Real.smoothTransition.nonneg _)

theorem pureCut_le_sub {δ u : ℝ} (_hδ : 0 < δ) (hu : δ ≤ u) :
    pureCut δ u ≤ u - δ := by
  exact mul_le_of_le_one_right (sub_nonneg.mpr hu) (Real.smoothTransition.le_one _)

theorem pureCut_eq_sub {δ u : ℝ} (hδ : 0 < δ) (hu : 2 * δ ≤ u) :
    pureCut δ u = u - δ := by
  rw [pureCut, Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ hδ).mpr (by linarith)), mul_one]

theorem contDiff_pureCut (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (pureCut δ) := by
  exact (contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const δ))

/-- A uniform approximation followed by the positive cutoff is both below
the target and uniformly close to it. -/
theorem pureCut_approx {δ u v : ℝ} (hδ : 0 < δ) (hv : 0 ≤ v)
    (huv : |u - v| < δ / 2) :
    0 ≤ pureCut δ u ∧ pureCut δ u ≤ v ∧ |pureCut δ u - v| < 3 * δ := by
  have hnonneg := pureCut_nonneg hδ u
  have habs := abs_lt.mp huv
  have hle : pureCut δ u ≤ v := by
    by_cases hu : u ≤ δ
    · rw [pureCut_zero hδ hu]
      exact hv
    · exact (pureCut_le_sub hδ (le_of_not_ge hu)).trans (by linarith)
  refine ⟨hnonneg, hle, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  by_cases hu : 2 * δ ≤ u
  · rw [pureCut_eq_sub hδ hu]
    linarith
  · have hu' := lt_of_not_ge hu
    linarith

/-- The cutoff retains smooth compact support in the prescribed region. -/
theorem smoothCompactlySupportedIn_pureCut {d : ℕ} {O : Set (Space d)}
    {g : Space d → ℝ} (hg : SmoothCompactlySupportedIn O g)
    {δ : ℝ} (hδ : 0 < δ) :
    SmoothCompactlySupportedIn O (fun x => pureCut δ (g x)) := by
  refine ⟨(contDiff_pureCut δ).comp hg.1, ?_, ?_⟩
  · exact hg.2.1.comp_left (pureCut_zero hδ hδ.le)
  · apply Subset.trans (closure_mono (fun x hx => ?_)) hg.2.2
    exact fun hzero => hx (by
      change pureCut δ (g x) = 0
      rw [hzero, pureCut_zero hδ hδ.le])

/-- The closed new support, not just its pointwise positive set, lies in
the old positive support. The reserve `δ/2` prevents boundary leakage. -/
theorem tsupport_pureCut_subset_positive {d : ℕ}
    {f g : Space d → ℝ} (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ)
    (hgf : ∀ x, |g x - f x| < δ / 2) :
    tsupport (fun x => pureCut δ (g x)) ⊆ {x | 0 < f x} := by
  have hs : Function.support (fun x => pureCut δ (g x)) ⊆ {x | δ ≤ g x} := by
    intro x hx
    by_contra h
    exact hx (pureCut_zero hδ (le_of_not_ge h))
  have hcl : tsupport (fun x => pureCut δ (g x)) ⊆ {x | δ ≤ g x} :=
    closure_minimal hs (isClosed_le continuous_const hg)
  intro x hx
  have hlow := hcl hx
  change δ ≤ g x at hlow
  have herr := (abs_lt.mp (hgf x)).2
  change 0 < f x
  linarith

/-- SV-20.23, analytic catalog: one countable deterministic family of pure
profiles approximates every pure profile from below, with arbitrary uniform
accuracy and with closed support inside the old open positive support. -/
theorem exists_countable_pure_profiles {d : ℕ} (O : Set (Space d)) :
    ∃ F : Set (PureProfile O), F.Countable ∧
      ∀ f : PureProfile O, ∀ ε > 0, ∃ g ∈ F,
        (∀ x, 0 ≤ g.1 x ∧ g.1 x ≤ f.1 x ∧ |g.1 x - f.1 x| < ε) ∧
          tsupport g.1 ⊆ {x | 0 < f.1 x} := by
  classical
  obtain ⟨G, hGc, hGs, hGd⟩ := exists_countableSmoothProfiles O
  have : _root_.Countable ↥G := hGc.to_subtype
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let make : ℕ × ↥G → PureProfile O := fun p =>
    ⟨fun x => pureCut (δ p.1) (p.2.1 x),
      smoothCompactlySupportedIn_pureCut (hGs _ p.2.2) (hδ p.1),
      fun x => pureCut_nonneg (hδ p.1) _⟩
  refine ⟨range make, countable_range make, ?_⟩
  intro f ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 4)
  have hn' : δ n < ε / 4 := hn
  obtain ⟨g, hg, hgf⟩ := hGd f.1 f.2.1 (δ n / 2) (half_pos (hδ n))
  refine ⟨make (n, ⟨g, hg⟩), mem_range_self _, ?_, ?_⟩
  · intro x
    obtain ⟨h0, hle, herr⟩ := pureCut_approx (hδ n) (f.2.2 x) (hgf x)
    exact ⟨h0, hle, herr.trans (by linarith)⟩
  · exact tsupport_pureCut_subset_positive (hGs g hg).1.continuous (hδ n) hgf

/-- Small adapter of the existing generic scalar-weight homogeneity. -/
theorem weightedLen_mul_weight {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (P : ℝ → X) (a t : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    D.weightedLen (fun x => κ * w x) P a t =
      ENNReal.ofReal κ * D.weightedLen w P a t :=
  SupercriticalConformalCovariance.BiLip.weightedLength_const_mul
    (w ∘ D.val) (D.pt ∘ P) a t hκ

/-- Homogeneity commutes with the actual constrained path infimum, including
the empty-path case, since the scalar is strictly positive and finite. -/
theorem weightedDistOn_mul_weight {X : Type*} (E : ExtMetric X)
    (w : X → ℝ) (W : Set X) (x y : X) {κ : ℝ} (hκ : 0 < κ) :
    E.weightedDistOn (fun z => κ * w z) W (x, y) =
      ENNReal.ofReal κ * E.weightedDistOn w W (x, y) := by
  unfold ExtMetric.weightedDistOn HigherDimLQGMetric.weylDistOn
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hκ).ne' ENNReal.ofReal_ne_top]
  refine iInf_congr fun P => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => ?_
  exact SupercriticalConformalCovariance.BiLip.weightedLength_const_mul
    (w ∘ E.val) P 0 1 hκ

/-- Uniform reserve transfer for the chronological contract. Approximation
from below makes `w ≤ v`, so no rescaling of the chronological measure is
needed. The same threshold and the same actual own-region subinterval work. -/
theorem chronological_contract_stable_from_below {X : Type*} [TopologicalSpace X]
    {E D : ExtMetric X} {w v f f' : X → ℝ} {U W : Set X}
    {c c' b ε ε' κ : ℝ} (hκ : 0 < κ)
    (h : ChronologicalContract E D w f U W c b ε)
    (hlo : ∀ x ∈ U, w x ≤ v x) (hhi : ∀ x ∈ W, v x ≤ κ * w x)
    (hsupp : {x | 0 < f' x} ⊆ {x | 0 < f x})
    (hcc : κ * c ≤ c') (hε : ε ≤ ε') :
    ChronologicalContract E D v f' U W c' b ε' := by
  intro P μ hc hμ h0 h1 hvis
  have hadm : ChronologicalAdmissible D w U P μ := by
    refine ⟨hμ.1, hμ.2.1, hμ.2.2.1, ?_⟩
    intro a t ha hat ht hPU
    have hlen : D.weightedLen w P a t ≤ D.weightedLen v P a t := by
      unfold ExtMetric.weightedLen
      exact HigherDimLQGMetric.weightedLength_mono_weight
        (fun s hs => hlo (P s) (hPU hs))
    exact hlen.trans (hμ.2.2.2 a t ha hat ht hPU)
  have hvis' : ∃ s ∈ Icc (0 : ℝ) 1, 0 < f (P s) := by
    obtain ⟨s, hs, hfs⟩ := hvis
    exact ⟨s, hs, hsupp hfs⟩
  rcases h P μ hc hadm h0 h1 hvis' with ha | hi
  · left
    obtain ⟨a, t, ha, hat, ht, haW, htW, hmass, hcost, hcharge⟩ := ha
    refine ⟨a, t, ha, hat, ht, haW, htW, hmass, ?_, hcharge⟩
    calc E.weightedDistOn v W (P a, P t)
        ≤ E.weightedDistOn (fun x => κ * w x) W (P a, P t) :=
          E.weightedDistOn_mono_weight W hhi _
      _ = ENNReal.ofReal κ * E.weightedDistOn w W (P a, P t) :=
          weightedDistOn_mul_weight E w W _ _ hκ
      _ < ENNReal.ofReal κ * (ENNReal.ofReal c * μ (Icc a t)) :=
          (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hκ).ne'
            ENNReal.ofReal_ne_top).mpr hcost
      _ = ENNReal.ofReal (κ * c) * μ (Icc a t) := by
          rw [ENNReal.ofReal_mul hκ.le, mul_assoc]
      _ ≤ ENNReal.ofReal c' * μ (Icc a t) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hcc) le_rfl
  · right
    obtain ⟨a, t, ha, hat, ht, haW, htW, hbracket, hcost⟩ := hi
    exact ⟨a, t, ha, hat, ht, haW, htW,
      fun s hs hfs => hbracket s hs (hsupp hfs),
      hcost.trans_le (ENNReal.ofReal_le_ofReal hε)⟩

/-- The same reserve transfer for the local contract (witnesses in the
dominated buffer `U`): the endpoints and contacts are those of the old
alternative, so they stay in `U`. -/
theorem local_contract_stable_from_below {X : Type*} [TopologicalSpace X]
    {E D : ExtMetric X} {w v f f' : X → ℝ} {U W : Set X}
    {c c' b ε ε' κ : ℝ} (hκ : 0 < κ)
    (h : LocalChronologicalContract E D w f U W c b ε)
    (hlo : ∀ x ∈ U, w x ≤ v x) (hhi : ∀ x ∈ W, v x ≤ κ * w x)
    (hsupp : {x | 0 < f' x} ⊆ {x | 0 < f x})
    (hcc : κ * c ≤ c') (hε : ε ≤ ε') :
    LocalChronologicalContract E D v f' U W c' b ε' := by
  intro P μ hc hμ h0 h1 hvis
  have hadm : ChronologicalAdmissible D w U P μ := by
    refine ⟨hμ.1, hμ.2.1, hμ.2.2.1, ?_⟩
    intro a t ha hat ht hPU
    have hlen : D.weightedLen w P a t ≤ D.weightedLen v P a t := by
      unfold ExtMetric.weightedLen
      exact HigherDimLQGMetric.weightedLength_mono_weight
        (fun s hs => hlo (P s) (hPU hs))
    exact hlen.trans (hμ.2.2.2 a t ha hat ht hPU)
  have hvis' : ∃ s ∈ Icc (0 : ℝ) 1, 0 < f (P s) := by
    obtain ⟨s, hs, hfs⟩ := hvis
    exact ⟨s, hs, hsupp hfs⟩
  rcases h P μ hc hadm h0 h1 hvis' with ha | hi
  · left
    obtain ⟨a, t, ha, hat, ht, haU, htU, hmass, hcost, hcharge⟩ := ha
    refine ⟨a, t, ha, hat, ht, haU, htU, hmass, ?_, hcharge⟩
    calc E.weightedDistOn v W (P a, P t)
        ≤ E.weightedDistOn (fun x => κ * w x) W (P a, P t) :=
          E.weightedDistOn_mono_weight W hhi _
      _ = ENNReal.ofReal κ * E.weightedDistOn w W (P a, P t) :=
          weightedDistOn_mul_weight E w W _ _ hκ
      _ < ENNReal.ofReal κ * (ENNReal.ofReal c * μ (Icc a t)) :=
          (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hκ).ne'
            ENNReal.ofReal_ne_top).mpr hcost
      _ = ENNReal.ofReal (κ * c) * μ (Icc a t) := by
          rw [ENNReal.ofReal_mul hκ.le, mul_assoc]
      _ ≤ ENNReal.ofReal c' * μ (Icc a t) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hcc) le_rfl
  · right
    obtain ⟨a, t, ha, hat, ht, haU, htU, haW, htW, hbracket, hcost⟩ := hi
    exact ⟨a, t, ha, hat, ht, haU, htU, haW, htW,
      fun s hs hfs => hbracket s hs (hsupp hfs),
      hcost.trans_le (ENNReal.ofReal_le_ofReal hε)⟩

/-- From-below uniform profile approximation gives exactly the one-sided
relative weight bounds used in the preceding theorem. -/
theorem discount_approx_bounds {X : Type*} {f g : X → ℝ} {ξ κ : ℝ}
    (hξ : 0 < ξ) (hκ : 1 < κ) (hgf : ∀ x, g x ≤ f x)
    (herr : ∀ x, |g x - f x| < Real.log κ / ξ) :
    ∀ x, discount ξ f x ≤ discount ξ g x ∧
      discount ξ g x ≤ κ * discount ξ f x := by
  intro x
  constructor
  · exact Real.exp_le_exp.mpr (by nlinarith [hgf x])
  · have he := (abs_lt.mp (herr x)).1
    have hlog : ξ * (f x - g x) < Real.log κ := by
      have := (lt_div_iff₀ hξ).mp (show f x - g x < Real.log κ / ξ by linarith)
      nlinarith
    calc discount ξ g x = Real.exp (Real.log κ) * discount ξ f x *
        Real.exp (ξ * (f x - g x) - Real.log κ) := by
          simp only [discount, ← Real.exp_add]
          congr 1
          ring
      _ ≤ κ * discount ξ f x * 1 := by
          rw [Real.exp_log (zero_lt_one.trans hκ)]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hlog.le))
            (mul_nonneg (zero_lt_one.trans hκ).le (Real.exp_pos _).le)
      _ = κ * discount ξ f x := mul_one _

/-- Choose the relative error before testing any path or approximant. -/
theorem exists_profile_relative_reserve {c c' a₀ : ℝ} (hc : 0 < c)
    (hcc : c < c') (ha₀ : 0 < a₀) (ha₁ : a₀ < 1) :
    ∃ κ : ℝ, 1 < κ ∧ κ * c < c' ∧ κ * a₀ ≤ (1 + a₀) / 2 := by
  have h1 : 1 < c' / c := (lt_div_iff₀ hc).mpr (by simpa using hcc)
  have h2 : 1 < ((1 + a₀) / 2) / a₀ :=
    (lt_div_iff₀ ha₀).mpr (by linarith)
  obtain ⟨κ, hκ, hκup⟩ := exists_between (lt_min h1 h2)
  refine ⟨κ, hκ, ?_, ?_⟩
  · exact (lt_div_iff₀ hc).mp (hκup.trans_le (min_le_left _ _))
  · exact ((lt_div_iff₀ ha₀).mp (hκup.trans_le (min_le_right _ _))).le

/-- A uniform bound strictly below one on the confined baseline shell and
a positive original crossing lower bound give the retained insertion gain.
This never bounds approximation loss by an uncontrolled path length. -/
theorem insertion_gain_of_plateau {X : Type*} (D : ExtMetric X) (v : X → ℝ)
    (crossing : (ℝ → X) → Prop) {a a₀ : ℝ} (ha : 0 < a)
    (ha₀ : 0 < a₀) (ha₁ : a₀ < 1)
    (hlower : ∀ P, crossing P → ENNReal.ofReal a ≤ D.len P 0 1)
    (hplateau : ∀ P, crossing P → ∀ t ∈ Icc (0 : ℝ) 1,
      v (P t) ≤ (1 + a₀) / 2) :
    InsertionGain D v crossing ((1 - a₀) * a / 2) := by
  intro P hP hfinite
  have hL : D.len P 0 1 ≠ ∞ := hfinite.ne
  have haL : a ≤ (D.len P 0 1).toReal := by
    simpa only [ENNReal.toReal_ofReal ha.le] using ENNReal.toReal_mono hL (hlower P hP)
  have hA : 0 ≤ (1 + a₀) / 2 := by positivity
  have hgain : 0 ≤ (1 - a₀) * a / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ha₁.le) ha.le) (by norm_num)
  have hlen : D.weightedLen v P 0 1 ≤ ENNReal.ofReal ((1 + a₀) / 2) * D.len P 0 1 :=
    HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
      (w := v ∘ D.val) (P := D.pt ∘ P) (hplateau P hP)
  calc D.weightedLen v P 0 1 + ENNReal.ofReal ((1 - a₀) * a / 2)
      ≤ ENNReal.ofReal ((1 + a₀) / 2) * D.len P 0 1 +
          ENNReal.ofReal ((1 - a₀) * a / 2) := add_le_add hlen le_rfl
    _ = ENNReal.ofReal (((1 + a₀) / 2) * (D.len P 0 1).toReal + (1 - a₀) * a / 2) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hL]
      rw [← ENNReal.ofReal_mul hA,
        ← ENNReal.ofReal_add (mul_nonneg hA ENNReal.toReal_nonneg) hgain]
    _ ≤ ENNReal.ofReal (D.len P 0 1).toReal := by
      apply ENNReal.ofReal_le_ofReal
      have hprod := mul_nonneg (sub_nonneg.mpr ha₁.le) (sub_nonneg.mpr haL)
      nlinarith
    _ = D.len P 0 1 := ENNReal.ofReal_toReal hL

/-- SV-20.23, full reserve-preserving catalog conclusion. The only inputs
are the earlier baseline plateau/lower quantile and the fixed-depth
chronological contract. This discharges `CountablePureProfilesInput` for
the following finite-family assembly. No Borel selector is required to
construct the deterministic catalog. -/
theorem countable_pure_profiles {d : ℕ} {Ω : Type*} {O : Set (Space d)}
    (E D : Ω → ExtMetric (Space d)) (ξ : ℝ) (hξ : 0 < ξ)
    (U W : Set (Space d)) (crossing : (ℝ → Space d) → Prop)
    (construction : Set Ω) (constructed : Ω → PureProfile O)
    (a a₀ cA c₁ ε : ℝ) (ha : 0 < a) (ha₀ : 0 < a₀) (ha₁ : a₀ < 1)
    (hcA : 0 < cA) (hcc : cA < c₁) (hε : 0 < ε)
    (hbaseline : BaselinePlateauInput D ξ crossing construction constructed a a₀)
    (hcontract : FixedDepthChronologicalInput E D ξ U W construction constructed cA ε) :
    CountablePureProfilesInput E D ξ U W crossing construction constructed
      ((1 - a₀) * a) c₁ ε := by
  obtain ⟨κ, hκ, hcκ, haκ⟩ := exists_profile_relative_reserve hcA hcc ha₀ ha₁
  obtain ⟨F, hFc, happrox⟩ := exists_countable_pure_profiles O
  refine ⟨F, hFc, ?_⟩
  intro ω hω
  obtain ⟨b, hb, hold⟩ := hcontract ω hω
  obtain ⟨g, hg, hpoint, hsupp⟩ := happrox (constructed ω) (Real.log κ / ξ)
    (div_pos (Real.log_pos hκ) hξ)
  have hweights := discount_approx_bounds hξ hκ
    (fun x => (hpoint x).2.1) (fun x => (hpoint x).2.2)
  have hsupport : {x | 0 < g.1 x} ⊆ {x | 0 < (constructed ω).1 x} := by
    intro x hx
    exact hsupp (subset_tsupport g.1 (ne_of_gt hx))
  refine ⟨g, hg, hsupport, b, hb, ?_, ?_⟩
  · apply insertion_gain_of_plateau (D ω) (discount ξ g.1) crossing ha ha₀ ha₁
    · intro P hP
      exact (hbaseline ω hω P hP).1
    · intro P hP t ht
      exact ((hweights (P t)).2.trans
        (mul_le_mul_of_nonneg_left ((hbaseline ω hω P hP).2 t ht)
          (zero_lt_one.trans hκ).le)).trans haκ
  · exact local_contract_stable_from_below (zero_lt_one.trans hκ) hold
      (fun x _ => (hweights x).1) (fun x _ => (hweights x).2)
      hsupport hcκ.le (half_le_self hε.le)

end PositiveQMetric.S20

#print axioms PositiveQMetric.S20.exists_countable_pure_profiles
#print axioms PositiveQMetric.S20.chronological_contract_stable_from_below
#print axioms PositiveQMetric.S20.local_contract_stable_from_below
#print axioms PositiveQMetric.S20.discount_approx_bounds
#print axioms PositiveQMetric.S20.insertion_gain_of_plateau
#print axioms PositiveQMetric.S20.countable_pure_profiles
