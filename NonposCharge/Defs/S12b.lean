import NonposCharge.Defs.S12a

/-!
# Definitions of Section 12 which are not in `Defs/S12a.lean`

| text | Lean |
|---|---|
| `(D,E) ∈ 𝒩_{ε,A}`, (12.1) | `IsFar ε A D E` |
| the event `𝒢_t(R,A,ε,m)`, Lemma 12.8 | `S.confineEvent ξ t R A ε m` |
| `(M_*^F)_F` for a sequence `(d_n^F)_F`, Lemma 12.9(b) | `lowerLim M : FamLSC d` (`tendsto_lowerLim`: it is the limit as `r ↓ 0` in the text) |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- `(D,E) ∈ 𝒩_{ε,A}`, (12.1): there is a `D`-path `Q` in `𝐑` joining `∂C_4` to `∂C_8` with `len_D(Q) ≤ A`, such that `E(p,p';𝖴) > len_D(Q_{pp'}) + ε` for all subpaths of `Q` one of whose
endpoints `p` is in `C_5` and the other one `p'` is not in `C°_7`; the endpoints can occur in both orders. In the text `D, E` are locally regular; this is a hypothesis of the statements, or it
holds almost surely. The reversal of a path joining `∂C_8` to `∂C_4` joins `∂C_4` to `∂C_8`, so only one direction is written. -/
def IsFar (ε A : ℝ) (D E : ExtMetric (Space d)) : Prop :=
  ∃ (Q : ℝ → Space d) (a b : ℝ), D.IsCurve Q a b ∧ MapsTo Q (Icc a b) ringR ∧ Q a ∈ lsph 0 4 ∧ Q b ∈ lsph 0 8 ∧
    D.len Q a b ≤ ENNReal.ofReal A ∧ ∀ s s' : ℝ, a ≤ s → s ≤ s' → s' ≤ b →
      (Q s ∈ cbox 0 5 ∧ Q s' ∉ obox 0 7) ∨ (Q s' ∈ cbox 0 5 ∧ Q s ∉ obox 0 7) →
      D.len Q s s' + ENNReal.ofReal ε < intDist E ringU (Q s) (Q s')

/-- The event `𝒢_t(R,A,ε,m)` of **Lemma 12.8** (`lem:confine`): `d̃_t(x,y;C_{2^m}) ≤ d̃_t(x,y) + ε` for all `x, y ∈ C_R` with `d̃_t(x,y) ≤ A`. (If `R > 2^m`, the left side is `∞` for `x ∉ C_{2^m}`; the
lemma is about `m → ∞`.) -/
def Setup.confineEvent [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (ξ : ℝ) (t : ℝ≥0) (R A : ℕ) (ε : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, S.dTilde ξ t ω (x, y) ≤ A →
    intDist (S.dTilde ξ t ω) (cbox 0 ((2 : ℝ) ^ m)) x y ≤ S.dTilde ξ t ω (x, y) + ENNReal.ofReal ε}

/-! ### The lower limit of a sequence of families -/

/-- `inf {φ(x',y') : x', y' ∈ F, |x'-x|_∞ < r, |y'-y|_∞ < r}`, for `p = (x,y)`. -/
def nearInf (F : Set (Space d)) (φ : F × F → ℝ≥0∞) (p : Space d × Space d) (r : ℝ) : ℝ≥0∞ :=
  ⨅ (p' : F × F) (_ : (p'.1 : Space d) ∈ obox p.1 r) (_ : (p'.2 : Space d) ∈ obox p.2 r), φ p'

theorem nearInf_le_nearInf {F : Set (Space d)} (φ : F × F → ℝ≥0∞) {p q : Space d × Space d} {r s : ℝ}
    (h₁ : obox q.1 s ⊆ obox p.1 r) (h₂ : obox q.2 s ⊆ obox p.2 r) : nearInf F φ p r ≤ nearInf F φ q s :=
  le_iInf fun p' => le_iInf fun h => le_iInf fun h' => iInf_le_of_le p' (iInf_le_of_le (h₁ h) (iInf_le_of_le (h₂ h') le_rfl))

theorem obox_half_subset {x y : Space d} {r : ℝ} (h : y ∈ obox x (r / 2)) : obox y (r / 2) ⊆ obox x r := fun z hz i => by
  have h1 := abs_sub_le (z i) (y i) (x i)
  have h2 := hz i
  have h3 := h i
  linarith

/-- `M_*^F(x,y) = lim_{r ↓ 0} liminf_n inf {d_n^F(x',y') : x', y' ∈ F, |x'-x|_∞ < r, |y'-y|_∞ < r}`, **Lemma 12.9(b)** (`lem:sandwich`), for the sequence `M n = (d_n^F)_F`. The expression increases as `r`
decreases, so the limit is the supremum over `r > 0` (`tendsto_lowerLim`). It is lsc, so `(M_*^F)_F` is an element of `∏_F LSC(F)`. -/
def lowerLim (M : ℕ → FamLSC d) : FamLSC d := fun F =>
  ⟨fun p => ⨆ (r : ℝ) (_ : 0 < r), liminf (fun n => nearInf (F : Set (Space d)) (M n F) (p.1, p.2) r) atTop, by
    intro p c hc
    obtain ⟨r, hr⟩ := lt_iSup_iff.1 hc
    obtain ⟨hr0, hr⟩ := lt_iSup_iff.1 hr
    have hmem : ∀ x : Space d, x ∈ obox x (r / 2) := fun x i => by simpa using half_pos hr0
    have h1 : ∀ᶠ q : F.1 × F.1 in 𝓝 p, (q.1 : Space d) ∈ obox (p.1 : Space d) (r / 2) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.eventually_mem
        ((HigherDimLFPP.DGZ.isOpen_obox _ _).mem_nhds (hmem _))
    have h2 : ∀ᶠ q : F.1 × F.1 in 𝓝 p, (q.2 : Space d) ∈ obox (p.2 : Space d) (r / 2) :=
      (continuous_subtype_val.comp continuous_snd).continuousAt.eventually_mem
        ((HigherDimLFPP.DGZ.isOpen_obox _ _).mem_nhds (hmem _))
    filter_upwards [h1, h2] with q hq1 hq2
    refine hr.trans_le (le_trans ?_ (le_iSup₂_of_le (r / 2) (half_pos hr0) le_rfl))
    exact liminf_le_liminf (Eventually.of_forall fun n => nearInf_le_nearInf _ (obox_half_subset hq1) (obox_half_subset hq2))⟩

theorem lowerLim_apply (M : ℕ → FamLSC d) (F : Polycube d) (p : F.1 × F.1) : lowerLim M F p =
    ⨆ (r : ℝ) (_ : 0 < r), liminf (fun n => nearInf (F : Set (Space d)) (M n F) (p.1, p.2) r) atTop := rfl

/-- `lowerLim M F p` is the limit as `r ↓ 0`, as in the text. -/
theorem tendsto_lowerLim (M : ℕ → FamLSC d) (F : Polycube d) (p : F.1 × F.1) :
    Tendsto (fun r : ℝ => liminf (fun n => nearInf (F : Set (Space d)) (M n F) (p.1, p.2) r) atTop) (𝓝[>] 0)
      (𝓝 (lowerLim M F p)) := by
  rw [lowerLim_apply]
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨r, hr⟩ := lt_iSup_iff.1 hc
    obtain ⟨hr0, hr⟩ := lt_iSup_iff.1 hr
    filter_upwards [Ioo_mem_nhdsGT hr0] with s hs
    refine hr.trans_le (liminf_le_liminf (Eventually.of_forall fun n => ?_))
    exact nearInf_le_nearInf _ (fun z hz i => (hz i).trans hs.2) fun z hz i => (hz i).trans hs.2
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (le_iSup₂_of_le (f := fun (r : ℝ) (_ : 0 < r) =>
      liminf (fun n => nearInf (F : Set (Space d)) (M n F) (p.1, p.2) r) atTop) s hs le_rfl).trans_lt hc

end NonposCharge
