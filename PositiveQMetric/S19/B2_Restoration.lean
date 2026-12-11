import PositiveQMetric.S19.B_16
import PositiveQMetric.S19.B_20
import PositiveQMetric.S19.Collector
import PositiveQMetric.S19.Iteration
import PositiveQMetric.S13.Cubical

/-!
# SV-19.18–SV-19.19 on the actual hybrid curve (pathwise part of Lemma 13.37)

Lemma 13.37, paper p. 88, text lines 4657–4682, and the bookkeeping paragraph after it
(lines 4683–4697). Blueprint `blueprint/SV-19.md`, steps SV-19.18 and SV-19.19.

This file works at one outcome: a competitor `D`, the canonical metric `E` (lower
semicontinuous), the cubical thin shells `S_j = {R_j < |x − z|_∞ < R_{j+1}}` with physical
radii `R_j = ρ r_j ↑`, and the pathwise connector conclusion (13.33) of Lemma 13.36
(`B2ShellConnectors`, the a.s. conclusion of `lemma13_36_full`). For every hybrid curve of
`S19/B_20.lean` that is fresh in the working region and whose endpoints lie outside the
limiting cube:

* SV-19.18 (`b2_shell_contacts`): the chronological first-to-last collector intervals
  `I_j = [a_j, b_j]` on the **current** hybrid curve, the two untouched shell arms of each
  shell (whose chronological mass is their actual `D`-length, by `HybridCurve.fresh_arm`),
  the selected contacts `t⁻_j ≤ a_j ≤ b_j ≤ t⁺_j`, and the actual `E`-connector in `S_j`;
* SV-19.19, first conclusion (`b2_restoration_input`): the restoration in exactly the form
  of B_20's `SV19_19RestorationInput`, with `H = Σ_j q^j H_{j,ε}` and `q = ε/(c+ε)`;
* SV-19.19, second conclusion (`b2_collector_span_cap`): the collector-span cap under the
  no-shortcut premise, with its own constant `1/(1−q) + H/(c+ε)`.

The scalar iteration is `s19_exists_restoration_index` / `s19_collector_span_of_no_shortcut`
(`Iteration.lean`) and the collector geometry is `s19_exists_nested_collector_shells`
(`Collector.lean`); both are applied to the actual chronological measure
`hy.chronology c`, so the iteration's hypotheses are proved here from the source geometry,
not assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric.S19

variable {d : ℕ}

/-! ### The thin shells and their crossing arms -/

/-- The open thin shell `S_j = {R_j < |x − z|_∞ < R_{j+1}}` (blueprint SV-19.13:
`S_j = {r_j < ‖(x−z)/ρ‖_∞ < r_{j+1}}`, here with physical radii `R_j = ρ r_j`). -/
def b2Shell (z : Space d) (R : ℕ → ℝ) (j : ℕ) : Set (Space d) :=
  {x | R j < linfDist z x ∧ linfDist z x < R (j + 1)}

/-- A continuous crossing arm of the closed `j`th shell (blueprint SV-19.13: "every
continuous crossing arm of the closed `j`th shell"): a Euclidean continuous curve on
`[a,b]`, `a < b`, with values in the closed shell `R_j ≤ |x − z|_∞ ≤ R_{j+1}`, from one
boundary sphere to the other, in either orientation. -/
def b2ShellArm (z : Space d) (R : ℕ → ℝ) (j : ℕ) (A : ℝ → Space d) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn A (Icc a b) ∧
    (∀ t ∈ Icc a b, R j ≤ linfDist z (A t) ∧ linfDist z (A t) ≤ R (j + 1)) ∧
    ((linfDist z (A a) = R (j + 1) ∧ linfDist z (A b) = R j) ∨
      (linfDist z (A a) = R j ∧ linfDist z (A b) = R (j + 1)))

/-- The pathwise conclusion (13.33) of Lemma 13.36 at one outcome, for the cubical shells
and their crossing arms: every two finite `D`-arms crossing the `j`th shell have selected
actual contacts joined by an actual `E`-path in the open shell `S_j` of cost
`≤ ε (len_D A⁻ + len_D A⁺) + s H_j`. This is literally the almost-sure clause of
`lemma13_36_full` with `S := b2Shell z R` and `IsArm := b2ShellArm z R`. -/
def B2ShellConnectors (D E : ExtMetric (Space d)) (z : Space d) (R : ℕ → ℝ) (ε : ℝ)
    (s : ℝ≥0∞) (H : ℕ → ℝ≥0∞) : Prop :=
  ∀ (j : ℕ) (Am Ap : ℝ → Space d) (am bm ap bp : ℝ), b2ShellArm z R j Am am bm →
    b2ShellArm z R j Ap ap bp → D.IsCurve Am am bm → D.IsCurve Ap ap bp →
    D.len Am am bm < ∞ → D.len Ap ap bp < ∞ →
    ∃ tm ∈ Icc am bm, ∃ tp ∈ Icc ap bp, ∃ (γ : ℝ → Space d) (c₀ c₁ : ℝ),
      E.IsCurve γ c₀ c₁ ∧ γ c₀ = Am tm ∧ γ c₁ = Ap tp ∧ MapsTo γ (Icc c₀ c₁) (b2Shell z R j) ∧
      E.len γ c₀ c₁ ≤ ENNReal.ofReal ε * (D.len Am am bm + D.len Ap ap bp) + s * H j

/-- Closed-interval values from open-interval values and the two endpoint values. -/
theorem b2_Icc_bounds {f : ℝ → ℝ} {u a lo hi : ℝ}
    (hu : lo ≤ f u ∧ f u ≤ hi) (ha : lo ≤ f a ∧ f a ≤ hi)
    (hin : ∀ t ∈ Ioo u a, lo < f t ∧ f t < hi) :
    ∀ t ∈ Icc u a, lo ≤ f t ∧ f t ≤ hi := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · rw [← h1]; exact hu
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · rw [h2]; exact ha
  have := hin t ⟨h1, h2⟩
  exact ⟨this.1.le, this.2.le⟩

/-- The closed shell lies in a compact sublevel set of the cubical radius. -/
theorem b2_shell_subset_sublevel (z : Space d) (R : ℕ → ℝ) (j : ℕ) :
    b2Shell z R j ⊆ {x | linfDist z x ≤ R (j + 1)} := fun _ hx => hx.2.le

/-! ### SV-19.18 on the actual hybrid curve -/

/-- **SV-19.18 for the actual hybrid curve.** On a hybrid curve (`S19/B_20.lean`) fresh in
the working region `work ⊇ {R_0 ≤ |x−z|_∞ < R_∞}`, with both endpoints outside the limiting
cube and a visit to the initial collector `{|x−z|_∞ ≤ R_0}`, there are, for every shell `j`:
the first-to-last collector interval `[a_j, b_j]` (it contains every visit to
`{|x−z|_∞ ≤ R_j}`, and its endpoints lie on the sphere of radius `R_j`), selected contacts
`t⁻_j ≤ a_j ≤ b_j ≤ t⁺_j` on the two untouched shell arms, and an actual `E`-connector in
`S_j` between the contacts, such that, with `μ = hy.chronology c` and `arm_j` the sum of the
two untouched arms' actual `D`-lengths:

* `μ(I_j) ≤ μ([t⁻_j, t⁺_j])` and `μ(I_j) ≤ μ([0,T])`;
* `arm_j + μ(I_j) ≤ μ(I_{j+1})` (the arms' chronological mass *is* their `D`-length,
  by freshness; the two arm masses sum to at most `T_{j+1} − T_j`);
* `len_E(connector) ≤ ε arm_j + s H_j` (13.33). -/
theorem b2_shell_contacts {D E : ExtMetric (Space d)} {O : OriginalPath D}
    (hy : HybridCurve O E) {work : Set (Space d)} (hf : hy.Fresh work)
    (z : Space d) (R : ℕ → ℝ) (hR : StrictMono R) {Rinf : ℝ} (hRinf : ∀ j, R j < Rinf)
    (hwork : ∀ x, R 0 ≤ linfDist z x → linfDist z x < Rinf → x ∈ work)
    (h0 : Rinf < linfDist z (hy.curve 0)) (hT : Rinf < linfDist z (hy.curve O.duration))
    (hvisit : ∃ t ∈ Icc (0 : ℝ) O.duration, linfDist z (hy.curve t) ≤ R 0)
    {ε : ℝ} {s : ℝ≥0∞} {H : ℕ → ℝ≥0∞} (hconn : B2ShellConnectors D E z R ε s H) (c : ℝ) :
    ∃ (a b tm tp : ℕ → ℝ) (arm : ℕ → ℝ≥0∞) (γ : ℕ → ℝ → Space d) (c₀ c₁ : ℕ → ℝ),
      ∀ j, 0 ≤ tm j ∧ tm j ≤ a j ∧ a j ≤ b j ∧ b j ≤ tp j ∧ tp j ≤ O.duration ∧
        linfDist z (hy.curve (a j)) = R j ∧ linfDist z (hy.curve (b j)) = R j ∧
        (∀ t ∈ Icc (0 : ℝ) O.duration, linfDist z (hy.curve t) ≤ R j → t ∈ Icc (a j) (b j)) ∧
        hy.curve (tm j) ∈ work ∧ hy.curve (tp j) ∈ work ∧
        hy.chronology c (Icc (a j) (b j)) ≤ hy.chronology c (Icc (tm j) (tp j)) ∧
        hy.chronology c (Icc (a j) (b j)) ≤ hy.chronology c (Icc 0 O.duration) ∧
        arm j + hy.chronology c (Icc (a j) (b j)) ≤
          hy.chronology c (Icc (a (j + 1)) (b (j + 1))) ∧
        E.IsCurve (γ j) (c₀ j) (c₁ j) ∧ γ j (c₀ j) = hy.curve (tm j) ∧
        γ j (c₁ j) = hy.curve (tp j) ∧ MapsTo (γ j) (Icc (c₀ j) (c₁ j)) (b2Shell z R j) ∧
        E.len (γ j) (c₀ j) (c₁ j) ≤ ENNReal.ofReal ε * arm j + s * H j := by
  classical
  set T := O.duration with hTdef
  set f : ℝ → ℝ := fun t => linfDist z (hy.curve t) with hfdef
  have hfc : ContinuousOn f (Icc 0 T) :=
    (HigherDimLQGMetric.DGZ.continuous_linfDist z).comp_continuousOn hy.continuous
  obtain ⟨a, b, u, v, hmain, -, hmass, hmassT, hbr⟩ :=
    s19_exists_nested_collector_shells (hy.chronology c) R O.duration_nonneg hfc hR hRinf
      h0 hT hvisit
  have hRj0 : ∀ j, R 0 ≤ R j := fun j => hR.monotone (Nat.zero_le j)
  have hRle : ∀ j, R j ≤ R (j + 1) := fun j => (hR (Nat.lt_succ_self j)).le
  have hinwork : ∀ j x, R j ≤ linfDist z x → linfDist z x ≤ R (j + 1) → x ∈ work :=
    fun j x h1 h2 => hwork x ((hRj0 j).trans h1) (h2.trans_lt (hRinf (j + 1)))
  -- the incoming arm `[u_j, a_j]` and the outgoing arm `[b_j, v_j]` lie in the closed shell
  have hclm : ∀ j, ∀ t ∈ Icc (u j) (a j), R j ≤ f t ∧ f t ≤ R (j + 1) := by
    intro j
    obtain ⟨-, -, -, -, -, hfa, -, hfu, -, hin, -, -⟩ := hmain j
    exact b2_Icc_bounds ⟨by rw [hfu]; exact hRle j, by rw [hfu]⟩
      ⟨by rw [hfa], by rw [hfa]; exact hRle j⟩ hin
  have hclp : ∀ j, ∀ t ∈ Icc (b j) (v j), R j ≤ f t ∧ f t ≤ R (j + 1) := by
    intro j
    obtain ⟨-, -, -, -, -, -, hfb, -, hfv, -, hout, -⟩ := hmain j
    exact b2_Icc_bounds ⟨by rw [hfb], by rw [hfb]; exact hRle j⟩
      ⟨by rw [hfv]; exact hRle j, by rw [hfv]⟩ hout
  have hmapsm : ∀ j, MapsTo hy.curve (Icc (u j) (a j)) work :=
    fun j t ht => hinwork j _ (hclm j t ht).1 (hclm j t ht).2
  have hmapsp : ∀ j, MapsTo hy.curve (Icc (b j) (v j)) work :=
    fun j t ht => hinwork j _ (hclp j t ht).1 (hclp j t ht).2
  have hbnn : ∀ j, 0 ≤ b j := fun j =>
    ((hmain j).1.trans (hmain j).2.1.le).trans (hmain j).2.2.1
  have haT : ∀ j, a j ≤ T := fun j => (hmain j).2.2.1.trans ((hmain j).2.2.2.1.le.trans
    (hmain j).2.2.2.2.1)
  -- freshness: the arms are retained original path, with chronological mass = D-length
  have hfm : ∀ j, D.IsCurve hy.curve (u j) (a j) ∧
      D.len hy.curve (u j) (a j) = ENNReal.ofReal (a j - u j) ∧
      hy.chronology c (Icc (u j) (a j)) = D.len hy.curve (u j) (a j) := fun j =>
    hy.fresh_arm hf (hmain j).1 (hmain j).2.1.le (haT j) (hmapsm j) c
  have hfp : ∀ j, D.IsCurve hy.curve (b j) (v j) ∧
      D.len hy.curve (b j) (v j) = ENNReal.ofReal (v j - b j) ∧
      hy.chronology c (Icc (b j) (v j)) = D.len hy.curve (b j) (v j) := fun j =>
    hy.fresh_arm hf (hbnn j) (hmain j).2.2.2.1.le (hmain j).2.2.2.2.1 (hmapsp j) c
  have harmm : ∀ j, b2ShellArm z R j hy.curve (u j) (a j) := by
    intro j
    obtain ⟨-, hua, -, -, -, hfa, -, hfu, -, -, -, -⟩ := hmain j
    exact ⟨hua, hy.continuous.mono (Icc_subset_Icc (hmain j).1 (haT j)), hclm j,
      Or.inl ⟨hfu, hfa⟩⟩
  have harmp : ∀ j, b2ShellArm z R j hy.curve (b j) (v j) := by
    intro j
    obtain ⟨-, -, -, hbv, hvT, -, hfb, -, hfv, -, -, -⟩ := hmain j
    exact ⟨hbv, hy.continuous.mono (Icc_subset_Icc (hbnn j) hvT), hclp j,
      Or.inr ⟨hfb, hfv⟩⟩
  have hlenm : ∀ j, D.len hy.curve (u j) (a j) < ∞ := fun j => by
    rw [(hfm j).2.1]; exact ENNReal.ofReal_lt_top
  have hlenp : ∀ j, D.len hy.curve (b j) (v j) < ∞ := fun j => by
    rw [(hfp j).2.1]; exact ENNReal.ofReal_lt_top
  choose tm htm tp htp γ c₀ c₁ hγ hγ0 hγ1 hγS hγlen using fun j =>
    hconn j hy.curve hy.curve (u j) (a j) (b j) (v j) (harmm j) (harmp j) (hfm j).1 (hfp j).1
      (hlenm j) (hlenp j)
  refine ⟨a, b, tm, tp, fun j => D.len hy.curve (u j) (a j) + D.len hy.curve (b j) (v j),
    γ, c₀, c₁, fun j => ?_⟩
  obtain ⟨hu0, -, hab, -, hvT, hfa, hfb, -, -, -, -, hcol⟩ := hmain j
  refine ⟨hu0.trans (htm j).1, (htm j).2, hab, (htp j).1, (htp j).2.trans hvT, hfa, hfb, hcol,
    hmapsm j (htm j), hmapsp j (htp j), (hbr j (tm j) (tp j) (htm j) (htp j)).1, hmassT j, ?_,
    hγ j, hγ0 j, hγ1 j, hγS j, hγlen j⟩
  have h := hmass j
  rw [(hfm j).2.2, (hfp j).2.2] at h
  exact h

/-! ### Affine reparametrization of a connector onto its contact interval -/

/-- The affine change of parameter from `[a,b]` onto `[c₀,c₁]`. -/
def b2Reparam (a b c₀ c₁ : ℝ) (t : ℝ) : ℝ := c₀ + (t - a) * ((c₁ - c₀) / (b - a))

theorem b2Reparam_continuous (a b c₀ c₁ : ℝ) : Continuous (b2Reparam a b c₀ c₁) := by
  unfold b2Reparam; fun_prop

theorem b2Reparam_left (a b c₀ c₁ : ℝ) : b2Reparam a b c₀ c₁ a = c₀ := by
  simp [b2Reparam]

theorem b2Reparam_right {a b : ℝ} (hab : a < b) (c₀ c₁ : ℝ) : b2Reparam a b c₀ c₁ b = c₁ := by
  unfold b2Reparam
  field_simp [(sub_pos.mpr hab).ne']
  ring

theorem b2Reparam_monotoneOn {a b c₀ c₁ : ℝ} (hab : a < b) (hc : c₀ ≤ c₁) :
    MonotoneOn (b2Reparam a b c₀ c₁) (Icc a b) := by
  intro x _ y _ hxy
  unfold b2Reparam
  have : 0 ≤ (c₁ - c₀) / (b - a) := div_nonneg (by linarith) (by linarith)
  nlinarith

theorem b2Reparam_mapsTo {a b c₀ c₁ : ℝ} (hab : a < b) (hc : c₀ ≤ c₁) :
    MapsTo (b2Reparam a b c₀ c₁) (Icc a b) (Icc c₀ c₁) := by
  intro t ht
  have hm := b2Reparam_monotoneOn hab hc
  refine ⟨?_, ?_⟩
  · have := hm (left_mem_Icc.mpr hab.le) ht ht.1
    rwa [b2Reparam_left] at this
  · have := hm ht (right_mem_Icc.mpr hab.le) ht.2
    rwa [b2Reparam_right hab] at this

/-- An `E`-curve on `[c₀,c₁]`, reparametrized affinely onto `[a,b]`, is an `E`-curve with
the same endpoints, the same image constraint and the same length. -/
theorem b2_reparam_curve {X : Type*} (E : ExtMetric X) {γ : ℝ → X} {a b c₀ c₁ : ℝ}
    (hab : a < b) (hγ : E.IsCurve γ c₀ c₁) :
    E.IsCurve (γ ∘ b2Reparam a b c₀ c₁) a b ∧
      (γ ∘ b2Reparam a b c₀ c₁) a = γ c₀ ∧ (γ ∘ b2Reparam a b c₀ c₁) b = γ c₁ ∧
      E.len (γ ∘ b2Reparam a b c₀ c₁) a b = E.len γ c₀ c₁ := by
  have hm := b2Reparam_monotoneOn (c₀ := c₀) (c₁ := c₁) hab hγ.1
  refine ⟨⟨hab.le, hγ.2.comp (b2Reparam_continuous a b c₀ c₁).continuousOn
    (b2Reparam_mapsTo hab hγ.1)⟩, by simp [b2Reparam_left], by
      simp [b2Reparam_right hab], ?_⟩
  have h := LQGMetric.MetricGeometry.curveLength_comp_of_continuousOn_monotoneOn (E.pt ∘ γ)
    hab.le (b2Reparam_continuous a b c₀ c₁).continuousOn hm
  rw [b2Reparam_left, b2Reparam_right hab] at h
  exact h

/-! ### SV-19.19 on the actual hybrid curve -/

/-- Each shell cost is finite when the discounted series is. -/
theorem b2_term_lt_top {q : ℝ} (hq : 0 < q) {H : ℕ → ℝ≥0∞}
    (hsum : ∑' j, ENNReal.ofReal (q ^ j) * H j < ∞) (j : ℕ) : H j < ∞ := by
  have hle : ENNReal.ofReal (q ^ j) * H j ≤ ∑' i, ENNReal.ofReal (q ^ i) * H i :=
    ENNReal.le_tsum (f := fun i => ENNReal.ofReal (q ^ i) * H i) j
  have hlt := hle.trans_lt hsum
  have hq0 : ENNReal.ofReal (q ^ j) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hq j)).ne'
  rcases ENNReal.mul_lt_top_iff.mp hlt with h | h | h
  · exact h.2
  · exact absurd h hq0
  · rw [h]; exact ENNReal.zero_lt_top

/-- The real discounted series equals the real value of the `ℝ≥0∞` series. -/
theorem b2_tsum_toReal {q : ℝ} (hq : 0 < q) {H : ℕ → ℝ≥0∞}
    (hsum : ∑' j, ENNReal.ofReal (q ^ j) * H j < ∞) :
    Summable (fun j => q ^ j * (H j).toReal) ∧
      ∑' j, q ^ j * (H j).toReal = (∑' j, ENNReal.ofReal (q ^ j) * H j).toReal := by
  have heq : (fun j => (ENNReal.ofReal (q ^ j) * H j).toReal) =
      fun j => q ^ j * (H j).toReal := by
    funext j
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hq.le j)]
  have hne : ∀ j, ENNReal.ofReal (q ^ j) * H j ≠ ∞ := fun j =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (b2_term_lt_top hq hsum j).ne
  refine ⟨heq ▸ ENNReal.summable_toReal hsum.ne, ?_⟩
  rw [ENNReal.tsum_toReal_eq hne, heq]

/-- The real recurrence data of the iteration, extracted from `b2_shell_contacts`. -/
theorem b2_real_recurrence {μ : Measure ℝ} [IsFiniteMeasure μ] {T : ℝ}
    {a b tm tp : ℕ → ℝ} {arm Hj : ℕ → ℝ≥0∞} {cost : ℕ → ℝ≥0∞} {ε : ℝ} (hε : 0 ≤ ε)
    {s : ℝ≥0∞} (hs : s < ∞) (hH : ∀ j, Hj j < ∞)
    (hJ : ∀ j, μ (Icc (a j) (b j)) ≤ μ (Icc (tm j) (tp j)))
    (hL : ∀ j, μ (Icc (a j) (b j)) ≤ μ (Icc 0 T))
    (harm : ∀ j, arm j + μ (Icc (a j) (b j)) ≤ μ (Icc (a (j + 1)) (b (j + 1))))
    (hcost : ∀ j, cost j ≤ ENNReal.ofReal ε * arm j + s * Hj j) :
    (∀ j, 0 ≤ (μ (Icc (a j) (b j))).toReal) ∧
      (∀ j, (μ (Icc (a j) (b j))).toReal ≤ (μ (Icc 0 T)).toReal) ∧
      (∀ j, (μ (Icc (a j) (b j))).toReal ≤ (μ (Icc (tm j) (tp j))).toReal) ∧
      (∀ j, (arm j).toReal ≤
        (μ (Icc (a (j + 1)) (b (j + 1)))).toReal - (μ (Icc (a j) (b j))).toReal) ∧
      (∀ j, cost j < ∞) ∧
      (∀ j, (cost j).toReal ≤ ε * (arm j).toReal + s.toReal * (Hj j).toReal) := by
  have harmfin : ∀ j, arm j < ∞ := fun j =>
    (le_self_add.trans (harm j)).trans_lt (measure_lt_top _ _)
  have hrhs : ∀ j, ENNReal.ofReal ε * arm j + s * Hj j < ∞ := fun j =>
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (harmfin j),
      ENNReal.mul_lt_top hs (hH j)⟩
  refine ⟨fun j => ENNReal.toReal_nonneg, fun j => ENNReal.toReal_mono (measure_ne_top _ _) (hL j),
    fun j => ENNReal.toReal_mono (measure_ne_top _ _) (hJ j), fun j => ?_,
    fun j => (hcost j).trans_lt (hrhs j), fun j => ?_⟩
  · have h := ENNReal.toReal_mono (measure_ne_top _ _) (harm j)
    rw [ENNReal.toReal_add (harmfin j).ne (measure_ne_top _ _)] at h
    linarith
  · have h := ENNReal.toReal_mono (hrhs j).ne (hcost j)
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (harmfin j).ne)
      (ENNReal.mul_ne_top hs.ne (hH j).ne), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hε] at h

/-- **SV-19.19, first conclusion (restoration), on the actual hybrid curve.** Fix
`0 < c`, `ε > 0`, `q = ε/(c+ε)`, the local unit `0 < s < ∞` and shell costs `H_j` with
finite discounted sum `H = Σ q^j H_j`, and assume the connector conclusion (13.33) of
Lemma 13.36 at this outcome. Then for every hybrid curve fresh in the working region
`work ⊇ {R_0 ≤ |x−z|_∞ < R_∞}`, with endpoints outside the limiting cube, a discount support
inside the open initial cube `{|x−z|_∞ < R_0}`, and a visit to that open cube, the
restoration holds in B_20's form: some selected shell connector, reparametrized on its
contact interval `J_j = [t⁻_j, t⁺_j]` of the current curve, stays in `work \ support`,
`J_j` contains every support visit, and `len_E ≤ c μ(J_j) + A s`, `A = 1 + (1−q)H`. -/
theorem b2_restoration_input {D E : ExtMetric (Space d)}
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => E p))
    {O : OriginalPath D} (hy : HybridCurve O E) {work support : Set (Space d)}
    (hf : hy.Fresh work) (z : Space d) (R : ℕ → ℝ) (hR : StrictMono R) {Rinf : ℝ}
    (hRinf : ∀ j, R j < Rinf)
    (hwork : ∀ x, R 0 ≤ linfDist z x → linfDist z x < Rinf → x ∈ work)
    (hsupp : ∀ x ∈ support, linfDist z x < R 0)
    (h0 : Rinf < linfDist z (hy.curve 0)) (hT : Rinf < linfDist z (hy.curve O.duration))
    (hvisit : ∃ t ∈ Icc (0 : ℝ) O.duration, linfDist z (hy.curve t) < R 0)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {s : ℝ≥0∞} (hs0 : 0 < s) (hstop : s < ∞)
    {H : ℕ → ℝ≥0∞} (hconn : B2ShellConnectors D E z R ε s H)
    (hsum : ∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j < ∞) :
    SV19_19RestorationInput E hy.curve (hy.chronology c) O.duration c (ε / (c + ε))
      (∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j).toReal s.toReal work support := by
  have : Fact (0 < c) := ⟨hc⟩
  obtain ⟨t₀, ht₀, hft₀⟩ := hvisit
  obtain ⟨a, b, tm, tp, arm, γ, c₀, c₁, hall⟩ :=
    b2_shell_contacts hy hf z R hR hRinf hwork h0 hT ⟨t₀, ht₀, hft₀.le⟩ hconn c
  set μ := hy.chronology c with hμ
  have hd : 0 < c + ε := by linarith
  have hq : 0 < ε / (c + ε) := div_pos hε hd
  have hq1 : ε / (c + ε) < 1 := (div_lt_one hd).mpr (by linarith)
  have hHfin := b2_term_lt_top hq hsum
  obtain ⟨hHsum, hHeq⟩ := b2_tsum_toReal hq hsum
  have hsr : 0 < s.toReal := ENNReal.toReal_pos hs0.ne' hstop.ne
  obtain ⟨hTnn, hTL, hTJ, hTarm, hcfin, hcost⟩ :=
    b2_real_recurrence (μ := μ) (T := O.duration) (a := a) (b := b) (tm := tm) (tp := tp)
      (arm := arm) (Hj := H) (cost := fun j => E.len (γ j) (c₀ j) (c₁ j)) hε.le hstop hHfin
      (fun j => (hall j).2.2.2.2.2.2.2.2.2.2.1) (fun j => (hall j).2.2.2.2.2.2.2.2.2.2.2.1)
      (fun j => (hall j).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun j => (hall j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  obtain ⟨j, hj⟩ := s19_exists_restoration_index hc hε hsr
    (fun j => (μ (Icc (a j) (b j))).toReal) (fun j => (μ (Icc (tm j) (tp j))).toReal)
    (fun j => (arm j).toReal) (fun j => (E.len (γ j) (c₀ j) (c₁ j)).toReal)
    (fun j => (H j).toReal) hTnn hTL hTJ hTarm hcost hHsum
  rw [hHeq] at hj
  obtain ⟨htm0, htma, hab, hbtp, htpT, hfa, hfb, hcol, -, -, -, -, -, hγ, hγ0, hγ1, hγS, -⟩ :=
    hall j
  -- the contact interval is nondegenerate: the strict visit lies strictly inside `[a_j, b_j]`
  have hRj0 : R 0 ≤ R j := hR.monotone (Nat.zero_le j)
  have ht₀I := hcol t₀ ht₀ (hft₀.le.trans hRj0)
  have hat₀ : a j < t₀ := lt_of_le_of_ne ht₀I.1 (by
    rintro rfl; rw [hfa] at hft₀; linarith)
  have ht₀b : t₀ < b j := lt_of_le_of_ne ht₀I.2 (by
    rintro rfl; rw [hfb] at hft₀; linarith)
  have hlt : tm j < tp j := (htma.trans_lt hat₀).trans (ht₀b.trans_le hbtp)
  obtain ⟨hγ', hγ'a, hγ'b, hγ'len⟩ := b2_reparam_curve E hlt hγ
  set A : ℝ := 1 + (1 - ε / (c + ε)) *
    (∑' i, ENNReal.ofReal ((ε / (c + ε)) ^ i) * H i).toReal with hA
  have hHnn : 0 ≤ (∑' i, ENNReal.ofReal ((ε / (c + ε)) ^ i) * H i).toReal :=
    ENNReal.toReal_nonneg
  have hA1 : 0 ≤ A := by
    rw [hA]; nlinarith [mul_nonneg (sub_pos.mpr hq1).le hHnn]
  have hA0 : 0 ≤ A * s.toReal := mul_nonneg hA1 hsr.le
  -- Euclidean continuity of the connector: an `E`-curve in a compact set (A.2)
  have hγc : ContinuousOn (γ j) (Icc (c₀ j) (c₁ j)) :=
    continuousOn_of_isCurve_compact E hElsc (S13.isCompact_linfDist_sublevel z (R (j + 1))) hγ
      (hγS.mono_right (b2_shell_subset_sublevel z R j))
  refine ⟨tm j, tp j, htm0, hlt, htpT, ?_, γ j ∘ b2Reparam (tm j) (tp j) (c₀ j) (c₁ j),
    hγc.comp (b2Reparam_continuous _ _ _ _).continuousOn (b2Reparam_mapsTo hlt hγ.1), hγ',
    by rw [hγ'a, hγ0], by rw [hγ'b, hγ1], ?_, ?_⟩
  · intro t ht hts
    have hI := hcol t ht ((hsupp _ hts).le.trans hRj0)
    exact ⟨htma.trans hI.1, hI.2.trans hbtp⟩
  · intro t ht
    have hx := hγS (b2Reparam_mapsTo hlt hγ.1 ht)
    refine ⟨hwork _ (hRj0.trans hx.1.le) (hx.2.trans (hRinf (j + 1))), fun hsx => ?_⟩
    exact absurd (hsupp _ hsx) (not_lt.mpr (hRj0.trans hx.1.le))
  · rw [hγ'len]
    have hfin := hcfin j
    have hJfin : μ (Icc (tm j) (tp j)) ≠ ∞ := measure_ne_top _ _
    calc E.len (γ j) (c₀ j) (c₁ j)
        = ENNReal.ofReal (E.len (γ j) (c₀ j) (c₁ j)).toReal := (ENNReal.ofReal_toReal hfin.ne).symm
      _ ≤ ENNReal.ofReal (c * (μ (Icc (tm j) (tp j))).toReal + A * s.toReal) :=
          ENNReal.ofReal_le_ofReal hj
      _ = ENNReal.ofReal c * μ (Icc (tm j) (tp j)) + ENNReal.ofReal (A * s.toReal) := by
          rw [ENNReal.ofReal_add (mul_nonneg hc.le ENNReal.toReal_nonneg) hA0,
            ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hJfin]

/-- **SV-19.19, second conclusion (collector-span cap), on the actual hybrid curve.** Under
the same connector conclusion and `0 < b ≤ 1`, assume that no chronological interval of
the current curve with endpoints in the working region and mass `≥ b s` admits an actual
`E`-path in `work` of cost `< c` times its mass. Then the chronological mass between any two
visits of the initial collector `{|x−z|_∞ ≤ R_0}` (hence the first-to-last span `T_0`) is at
most `[1/(1−q) + H/(c+ε)] s`. The constant is the span constant, distinct from the
restoration constant `A`. -/
theorem b2_collector_span_cap {D E : ExtMetric (Space d)}
    {O : OriginalPath D} (hy : HybridCurve O E) {work : Set (Space d)}
    (hf : hy.Fresh work) (z : Space d) (R : ℕ → ℝ) (hR : StrictMono R) {Rinf : ℝ}
    (hRinf : ∀ j, R j < Rinf)
    (hwork : ∀ x, R 0 ≤ linfDist z x → linfDist z x < Rinf → x ∈ work)
    (h0 : Rinf < linfDist z (hy.curve 0)) (hT : Rinf < linfDist z (hy.curve O.duration))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {s : ℝ≥0∞} (hstop : s < ∞)
    {H : ℕ → ℝ≥0∞} (hconn : B2ShellConnectors D E z R ε s H)
    (hsum : ∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j < ∞)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hno : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ O.duration → hy.curve t₁ ∈ work →
      hy.curve t₂ ∈ work → ENNReal.ofReal (b * s.toReal) ≤ hy.chronology c (Icc t₁ t₂) →
      ∀ (γ : ℝ → Space d) (c₀ c₁ : ℝ), E.IsCurve γ c₀ c₁ → γ c₀ = hy.curve t₁ →
        γ c₁ = hy.curve t₂ → MapsTo γ (Icc c₀ c₁) work →
        ENNReal.ofReal c * hy.chronology c (Icc t₁ t₂) ≤ E.len γ c₀ c₁) :
    ∀ t₁ ∈ Icc (0 : ℝ) O.duration, ∀ t₂ ∈ Icc (0 : ℝ) O.duration,
      linfDist z (hy.curve t₁) ≤ R 0 → linfDist z (hy.curve t₂) ≤ R 0 →
      (hy.chronology c (Icc t₁ t₂)).toReal ≤
        (1 / (1 - ε / (c + ε)) +
          (∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j).toReal / (c + ε)) * s.toReal := by
  have : Fact (0 < c) := ⟨hc⟩
  intro t₁ ht₁ t₂ ht₂ hf₁ hf₂
  obtain ⟨a, b', tm, tp, arm, γ, c₀, c₁, hall⟩ :=
    b2_shell_contacts hy hf z R hR hRinf hwork h0 hT ⟨t₁, ht₁, hf₁⟩ hconn c
  set μ := hy.chronology c with hμ
  have hd : 0 < c + ε := by linarith
  have hq : 0 < ε / (c + ε) := div_pos hε hd
  have hHfin := b2_term_lt_top hq hsum
  obtain ⟨hHsum, hHeq⟩ := b2_tsum_toReal hq hsum
  obtain ⟨hTnn, hTL, hTJ, hTarm, hcfin, hcost⟩ :=
    b2_real_recurrence (μ := μ) (T := O.duration) (a := a) (b := b') (tm := tm) (tp := tp)
      (arm := arm) (Hj := H) (cost := fun j => E.len (γ j) (c₀ j) (c₁ j)) hε.le hstop hHfin
      (fun j => (hall j).2.2.2.2.2.2.2.2.2.2.1) (fun j => (hall j).2.2.2.2.2.2.2.2.2.2.2.1)
      (fun j => (hall j).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun j => (hall j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hnoj : ∀ j, b * s.toReal ≤ (μ (Icc (tm j) (tp j))).toReal →
      c * (μ (Icc (tm j) (tp j))).toReal ≤ (E.len (γ j) (c₀ j) (c₁ j)).toReal := by
    intro j hbig
    obtain ⟨htm0, htma, hab, hbtp, htpT, -, -, -, hwm, hwp, -, -, -, hγ, hγ0, hγ1, hγS, -⟩ :=
      hall j
    have hmass : ENNReal.ofReal (b * s.toReal) ≤ μ (Icc (tm j) (tp j)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Icc (tm j) (tp j)))]
      exact ENNReal.ofReal_le_ofReal hbig
    have hRj0 : R 0 ≤ R j := hR.monotone (Nat.zero_le j)
    have h := hno (tm j) (tp j) htm0 ((htma.trans hab).trans hbtp) htpT hwm hwp hmass (γ j)
      (c₀ j) (c₁ j) hγ hγ0 hγ1 (fun t ht => hwork _ (hRj0.trans (hγS ht).1.le)
        ((hγS ht).2.trans (hRinf (j + 1))))
    have h' := ENNReal.toReal_mono (hcfin j).ne h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h'
  have hcap := s19_collector_span_of_no_shortcut hc hε ENNReal.toReal_nonneg hb hb1
    (fun j => (μ (Icc (a j) (b' j))).toReal) (fun j => (μ (Icc (tm j) (tp j))).toReal)
    (fun j => (arm j).toReal) (fun j => (E.len (γ j) (c₀ j) (c₁ j)).toReal)
    (fun j => (H j).toReal) hTnn hTL (fun j => ENNReal.toReal_nonneg) hTJ hTarm hcost hnoj
    hHsum
  rw [hHeq] at hcap
  obtain ⟨-, -, -, -, -, -, -, hcol, -⟩ := hall 0
  have hsub : Icc t₁ t₂ ⊆ Icc (a 0) (b' 0) :=
    Icc_subset_Icc (hcol t₁ ht₁ hf₁).1 (hcol t₂ ht₂ hf₂).2
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans hcap

/-! ### Two small consequences used by the producers and consumers -/

/-- The first clause of `SV19_13ShellGeometryInput` holds automatically for the cubical
crossing arms: the two endpoints of a crossing arm lie on different spheres. -/
theorem b2ShellArm_endpoints_ne (z : Space d) {R : ℕ → ℝ} (hR : StrictMono R) :
    ∀ j A a b, b2ShellArm z R j A a b → A a ≠ A b := by
  intro j A a b hA heq
  have hlt := hR (Nat.lt_succ_self j)
  rcases hA.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [heq] at h1 <;> linarith

/-- The chronological measure of the initial hybrid curve is original time. -/
theorem b2_initial_chronology {X : Type*} [TopologicalSpace X] {D : ExtMetric X}
    (O : OriginalPath D) (E : ExtMetric X) (c : ℝ) {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁)
    (h₂ : t₂ ≤ O.duration) :
    (HybridCurve.initial O E).chronology c (Icc t₁ t₂) = ENNReal.ofReal (t₂ - t₁) := by
  have hret : retainedTimes 0 O.duration [] = Icc 0 O.duration := by
    simp [retainedTimes]
  have hcan : (HybridCurve.initial O E).canonicalCost = 0 := rfl
  have hint : Icc t₁ t₂ ∩ Icc 0 O.duration = Icc t₁ t₂ :=
    inter_eq_left.mpr (Icc_subset_Icc h₁ h₂)
  simp only [HybridCurve.chronology, HybridCurve.originalTime, hcan, smul_zero, add_zero]
  change (volume.restrict (retainedTimes 0 O.duration [])) (Icc t₁ t₂) = _
  rw [hret, Measure.restrict_apply measurableSet_Icc, hint, Real.volume_Icc]

/-- **SV-19.19, the `D = E` remark.** For an original path of the canonical metric itself
that is an `E`-geodesic (parametrized by arclength) and `c ≤ 1`, the initial hybrid curve
satisfies the no-shortcut premise of the collector-span cap for every threshold and every
working region: any `E`-path between two of its points costs at least the chronological
mass between them. -/
theorem b2_initial_geodesic_no_shortcut {X : Type*} [TopologicalSpace X] {E : ExtMetric X}
    (O : OriginalPath E)
    (hgeod : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ O.duration →
      E (O.curve t₁, O.curve t₂) = E.len O.curve t₁ t₂)
    {c : ℝ} (hc1 : c ≤ 1) (t₁ t₂ : ℝ) (h₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ O.duration)
    (γ : ℝ → X) (c₀ c₁ : ℝ) (hγ : E.IsCurve γ c₀ c₁)
    (hγ0 : γ c₀ = (HybridCurve.initial O E).curve t₁)
    (hγ1 : γ c₁ = (HybridCurve.initial O E).curve t₂) :
    ENNReal.ofReal c * (HybridCurve.initial O E).chronology c (Icc t₁ t₂) ≤ E.len γ c₀ c₁ := by
  rw [b2_initial_chronology O E c h₁ h₂]
  have hdist : E (γ c₀, γ c₁) = ENNReal.ofReal (t₂ - t₁) := by
    rw [hγ0, hγ1]
    change E (O.curve t₁, O.curve t₂) = _
    rw [hgeod t₁ t₂ h₁ h₁₂ h₂, O.arclength t₁ t₂ h₁ h₁₂ h₂]
  calc ENNReal.ofReal c * ENNReal.ofReal (t₂ - t₁)
      ≤ 1 * ENNReal.ofReal (t₂ - t₁) := by
        gcongr
        exact ENNReal.ofReal_le_one.mpr hc1
    _ = E (γ c₀, γ c₁) := by rw [one_mul, hdist]
    _ ≤ E.len γ c₀ c₁ := E.le_len γ hγ.1

end PositiveQMetric.S19

#print axioms PositiveQMetric.S19.b2_shell_contacts
#print axioms PositiveQMetric.S19.b2_reparam_curve
#print axioms PositiveQMetric.S19.b2_restoration_input
#print axioms PositiveQMetric.S19.b2_collector_span_cap
#print axioms PositiveQMetric.S19.b2ShellArm_endpoints_ne
#print axioms PositiveQMetric.S19.b2_initial_geodesic_no_shortcut
