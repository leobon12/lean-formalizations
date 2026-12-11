import ConformalDimension.Marks.Link
import ConformalDimension.Main.Prop51Input

/-!
# Interfaces of blueprint B §B8–§B11 (packet PB-IF)

The exact statements of the last four links of part B's chain, as `Prop`s (no proofs here), so that packets PB9, PB10,
PB11 and PB-12 can prove them in parallel:

* `MarksBufferedStatement` — Lemma B8.1 (marks on buffered intervals, with the range hypothesis `U ≤ C₂ Σ A_i`);
* `EnvelopeStatement` — Proposition B9.1: (a) `EnvelopeCountStatement` (the simultaneous envelope bound (4.8)) and
  (b) `EnvelopeGeometryStatement` (the comparisons `S/J ≤ R`, `J/A ≤ R`, in the geometric form the consumers use);
* `ThinBandStatement` — Proposition B10.1 (absence of many thin bands (4.11)), uniform in `R₀` and in deterministic
  perturbations `f` with `|f| ≤ L_f`, for every metric family tied to PB7's cell marks (`IsEnvMetricFamily`);
* `RootedProductStatement` — Proposition B11.1 (= paper Proposition 5.1): exactly PC7's `Prop51Input`.

**Objects (all existing).** Environment `ω = (w, g, ϑ) ∈ envSpace d`, `P₀ = envLaw₀ d a (residualLaw d)`,
`P_* = palmLaw d a ξ (residualLaw d)` (PB12); clocks `t(u) = tClock ξ a ω u`, `J_t = jInt ξ ω t` (PB12); local marks
`M(t) = Marks.envMark L a γ ξ t ω` (PB7: unit mark of the metric read from the next cell start `cellAnchor t ω`, no phase
argument), cell marks `Marks.cellMark D Θ k ℓ` and the (M3) link (PB7, `Marks.ae_envMark_eq_cellMark_of_agree`); hulls,
`bigSphereRadii`, `rScale` (PA-1); `FStarB`, `vWeight` (PA-2); `envMetric`, `Prop51Input` (PC7).

**Standing hypotheses** of the four proofs: `RadialSetting d ξ Q a γ D L` (`2 ≤ d`, `0 < ξ`, `0 < a`, `0 < γ`,
`a + γ = Q`, `D` a strong metric, `L` a covariant version of `D` (PD3)). The statements themselves are hypothesis-free
`Prop`s; the report `planning/reports/PB-IF.md` gives the exact theorem each packet proves.

**The metric of B10/B11.** Marks are functionals of the unnormalized metric of `h + weightAt s` (PB7). The metric whose
thin bands are counted and whose hulls enter `v_j` is the normalized `D_{F+f}` (PC7's `envMetric D γ a ξ ω f`, scaled by
`J₀⁻¹`). The bridge between the two is the explicit hypothesis `IsEnvMetricFamily d ξ a γ L D' Dm`: a metric `D' ω`
satisfying PB7's (M3) link (`IsCellMarkMetric`; e.g. from PB7's agreement hypothesis `hagree`, `IsCellMarkMetric.of_agree`)
and a family `Dm ω f` with `J₀ · Dm ω f ∈ [e^{−ξc}, e^{ξc}] · D' ω` when `|f| ≤ c`, length and proper. PB-12 discharges it
for `Dm = envMetric D γ a ξ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Standing hypotheses -/

/-- **Standing hypotheses of blueprint B §B8–§B11** (B0; ruling C1): `d ≥ 2`, `ξ > 0`, drift `a = Q − γ > 0`, `γ > 0`,
`D` a strong metric with exponents `(ξ, Q)` (HigherDimLQGMetric), `L` a covariant version of `D` (PD3's
`Covariant.IsCovariantVersion`, e.g. `Covariant.covVersion ξ Q D`). The marks `M(t) = envMark L a γ ξ t` are those of
`L`; PB7's (M1)–(M3), B6.1–B6.3 are proved under exactly these hypotheses. -/
structure RadialSetting (d : ℕ) [NeZero d] (ξ Q a γ : ℝ) (D L : DistRd d → ContMetric d) : Prop where
  two_le : 2 ≤ d
  xi_pos : 0 < ξ
  a_pos : 0 < a
  gamma_pos : 0 < γ
  a_add_gamma : a + γ = Q
  strong : IsStrongExpMetric d ξ Q D
  covariant : Covariant.IsCovariantVersion d ξ Q D L

/-- The setting of Theorem 1.2 (`0 < γ < √(2d)`, `Q = d/γ + γ/2`, `a = d/γ − γ/2`, PC7's `Prop51Input`) with the
covariant version `L = Covariant.covVersion ξ Q D` (PD3) satisfies the standing hypotheses. -/
theorem RadialSetting.of_lt_sqrt [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d))
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D) :
    RadialSetting d ξ ((d : ℝ) / γ + γ / 2) ((d : ℝ) / γ - γ / 2) γ D
      (Covariant.covVersion ξ ((d : ℝ) / γ + γ / 2) D) where
  two_le := hd
  xi_pos := hξ
  a_pos := by
    have h2 : γ ^ 2 < 2 * d := (Real.lt_sqrt hγ.le).1 hγd
    have h3 : γ / 2 < (d : ℝ) / γ := by
      rw [lt_div_iff₀ hγ]
      nlinarith
    linarith
  gamma_pos := hγ
  a_add_gamma := by ring
  strong := hD
  covariant := Covariant.isCovariantVersion_covVersion hD

section Statements

variable [NeZero d]

/-! ### Lemma B8.1 -/

/-- **Lemma B8.1 (marks on buffered intervals, corrected: range hypothesis).** For `c₀, c₁, v > 0`, `C₂ ≥ 1` and every
`B > 0` there are `A₀ > 0` and `C ≥ 0` such that: for deterministic intervals `I_i = [b_i, c_i]` (`i ∈ S`, a finite set
of indices) with `|I_i| ≤ c₀ A_i` and `A_i ≥ A₀`, whose enlargements `Ĩ_i = [b_i − c₁A_i, c_i + c₁A_i]` are pairwise
disjoint (up to endpoints) and lie in a deterministic `u`-range `[u₀, u₀ + U]` with `U ≤ C₂ Σ_i A_i`,
`P_*[sup_{u ∈ I_i} M(t(u)) > e^{v A_i} for every i ∈ S] ≤ C^{|S|} e^{−B Σ_i A_i}`.

Here `M(t(u)) = Marks.envMark L a γ ξ (tClock ξ a ω u) ω` (PB7's local mark at the physical time `t(u)` of PB12's clock)
and `P_* = palmLaw d a ξ (residualLaw d)`; "`sup_{I_i} M(t(·)) > x`" is written "`∃ u ∈ I_i, x < M(t(u))`". The bound is
on the outer measure (the event need not be shown measurable). Sources of the proof (blueprint B §B8): B3.6
(`exists_lintegral_exp_tClock_sub_palmLaw_le`, PB3), B3.8 (`short_durations`, PB48), B7.2 (`anchors_exceedance` with
`clockStop`, PB48), B6.2 window form (`Marks.ae_envMark_le_window_palm`, PB7), B5.4 with the fine marks
(`Marks.resMark_fine_decomp`, PB7; `residual_decoupling_rv`, PB6). -/
def MarksBufferedStatement (d : ℕ) [NeZero d] (ξ a γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
      ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
        (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
        (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
        U ≤ C₂ * ∑ i ∈ S, A i →
        palmLaw d a ξ (Field.residualLaw d)
            {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
              ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L a γ ξ (tClock ξ a ω u) ω} ≤
          ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i)))

/-! ### Proposition B9.1 -/

/-- **The envelope process** `R(u) = ξ ∫_{−∞}^u e^{−ξ(u−w)} M(t(w)) dw` (blueprint B Proposition B9.1), as an
`ℝ≥0∞`-valued lower Lebesgue integral of PB7's local marks `M(t(w)) = Marks.envMark L a γ ξ (tClock ξ a ω w) ω`.
On `Ω_good`, in physical time, `R(u(t)) = J_t⁻¹ ∫_{−∞}^t e^{ξ w} M` (change of variables `w = u(t')`). -/
def envR (L : DistRd d → ContMetric d) (a γ ξ : ℝ) (ω : envSpace d) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ξ * ∫⁻ w in Iic u,
    ENNReal.ofReal (Real.exp (-(ξ * (u - w)))) * Marks.envMark L a γ ξ (tClock ξ a ω w) ω

open Classical in
/-- **Proposition B9.1 (a) (simultaneous envelope bound (4.8)).** For `ε, δ, B > 0` there are `L₀ > 0`, `C ≥ 0` such
that for every spacing `ℓ ≥ L₀`, every `n ≥ 1` and every deterministic `v₀`,
`P_*[#{1 ≤ j ≤ n : R(v₀ + jℓ) > e^{εℓ}} ≥ δn] ≤ C e^{−Bnℓ}` (outer measure). Sources of the proof (blueprint B §B9):
`MarksBufferedStatement` (B8.1, with the range hypothesis verified as in Remark B8.2), B6.3(b) (PB7's
`lintegral_envMark_uClock_rpow_eq`, `lintegral_envMark_zero_rpow_lt_top`), `u`-stationarity of `P_*` (PB12). -/
def EnvelopeCountStatement (d : ℕ) [NeZero d] (ξ a γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  ∀ ε δ B : ℝ, 0 < ε → 0 < δ → 0 < B →
    ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      palmLaw d a ξ (Field.residualLaw d)
          {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
            ENNReal.ofReal (Real.exp (ε * ℓ)) < envR L a γ ξ ω (v₀ + j * ℓ)).card} ≤
        ENNReal.ofReal (C * Real.exp (-(B * n * ℓ)))

/-- **A metric of the environment carrying PB7's (M3) link** (blueprint B §B6 (M3); PB7 interface item 5): `P₀`-a.s.,
`D' ω` is a proper length metric and for every physical time `t` the local mark is the cell mark of `D' ω`,
`M(t) = cellMark (D' ω) Θ ⌈t − Θ⌉ (−ξ w(t))` (`Θ = envPhase ω`). This is the conclusion of PB7's
`Marks.ae_envMark_eq_cellMark_of_agree` (see `IsCellMarkMetric.of_agree`); `D' ω` is the UNNORMALIZED metric (that of
`h(ω) − γ log|·| − a c_K` away from the root), e.g. `J₀(ω) · envMetric D γ a ξ ω 0`. -/
structure IsCellMarkMetric (d : ℕ) [NeZero d] (ξ a γ : ℝ) (L : DistRd d → ContMetric d)
    (D' : envSpace d → ContMetric d) : Prop where
  mark_eq : ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), ∀ t : ℝ,
    Marks.envMark L a γ ξ t ω = Marks.cellMark (D' ω) (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t)
  isLength : ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), (D' ω).IsLength
  proper : ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), ProperSpace (D' ω).Space

/-- **Proposition B9.1 (b) (envelope comparisons `S/J ≤ R`, `J/A ≤ R`), geometric form.** There is a constant
`c_E ≥ 0` (the index offset between a cell mark and the shells it controls; PB7's shells sit at `e^{j + Θ + 4}`) such
that for every metric `D'` carrying the (M3) link, `P₀`-a.s., for every `u`:
1. (`J/A ≤ R`, with (2.5) `D'(0, ∂B_{e^τ}) ≥ A(τ)`) every `q` with `|q| ≥ e^{t(u) + c_E}` has `J_{t(u)} ≤ R(u) D'(0, q)`;
2. (`S/J ≤ R`, with (2.5) `B_{e^τ}(0) ⊂ H•_{S(τ)}(0)`) for every real `ρ ≥ J_{t(u)} R(u)`,
   `B^E(0, e^{t(u) − c_E}) ⊆ H•_ρ(0; D')` (`Hull.hullClosed`).
Sources of the proof (blueprint B §B9 (b)): PB7's (M3) (`M3_cross`, `ofReal_physLam_add_le`, `isShellChain_physPath`),
PA-1's SH4 (`Hull.shellA_le`, `Hull.ball_subset_hullClosed_shellS`), change of variables `w = u(t')` and Cauchy–Schwarz
`(∫Z)² ≤ ∫(Z/M) ∫(ZM)`. -/
def EnvelopeGeometryStatement (d : ℕ) [NeZero d] (ξ a γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  ∃ cE : ℝ, 0 ≤ cE ∧ ∀ D' : envSpace d → ContMetric d, IsCellMarkMetric d ξ a γ L D' →
    ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (tClock ξ a ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ a ω u)) ≤ envR L a γ ξ ω u * ENNReal.ofReal ((D' ω).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ a ω u)) * envR L a γ ξ ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ a ω u - cE)) ⊆ Hull.hullClosed (D' ω) 0 ρ)

/-- **Proposition B9.1** = (a) `EnvelopeCountStatement` ∧ (b) `EnvelopeGeometryStatement`. -/
def EnvelopeStatement (d : ℕ) [NeZero d] (ξ a γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  EnvelopeCountStatement d ξ a γ L ∧ EnvelopeGeometryStatement d ξ a γ L

/-! ### Proposition B10.1 -/

/-- **The metric family of B10/B11** (blueprint B §B10 "General f", §B11 "Weyl comparison"; PB-IF bridge). `Dm ω f` is
the metric of `F(ω) + f` (normalized: `J_F(t(u)) = e^{ξu}`), `D' ω` the unnormalized cell-mark metric; `P₀`-a.s.:
* `D'` carries PB7's (M3) link and is a proper length metric (`IsCellMarkMetric`);
* (Weyl comparison) for continuous `f` with `|f| ≤ c`: `J₀ · Dm ω f ≤ e^{ξc} D' ω` and `D' ω ≤ e^{ξc} J₀ · Dm ω f`
  pointwise (`J₀ = jInt ξ ω 0`; with `f = 0, c = 0`: `D' = J₀ · Dm ω 0`);
* for bounded continuous `f`, `Dm ω f` is a proper length metric.
PB-12 proves it for `Dm = envMetric D γ a ξ` (PC7) and `D' ω = J₀(ω) · envMetric D γ a ξ ω 0` (or any version). -/
structure IsEnvMetricFamily (d : ℕ) [NeZero d] (ξ a γ : ℝ) (L : DistRd d → ContMetric d)
    (D' : envSpace d → ContMetric d) (Dm : envSpace d → C(Rd d, ℝ) → ContMetric d) : Prop
    extends IsCellMarkMetric d ξ a γ L D' where
  weyl : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), ∀ x y : Rd d,
      jInt ξ ω 0 * (Dm ω f).1 (x, y) ≤ Real.exp (ξ * c) * (D' ω).1 (x, y) ∧
        (D' ω).1 (x, y) ≤ Real.exp (ξ * c) * (jInt ξ ω 0 * (Dm ω f).1 (x, y))
  isLength_pert : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), (Dm ω f).IsLength
  proper_pert : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), ProperSpace (Dm ω f).Space

end Statements

/-- **The thin-band event** `E_j` of blueprint B §B10: `diam_M Σ_v(0) ≤ C₀ α^ζ R_j` for a.e. `v ∈ [b₁R_j, b₂R_j]`,
`R_j = rScale α R₀ j = R₀ α^j` (hull spheres `Σ_v = ∂H°_v` of PA-1; `bigSphereRadii M 0 c = {v | c < diam_M Σ_v(0)}`).
`¬ F_*^{(b)}(0, j)` is the thin-band event at index `j − 1` with `(b₁, b₂, C₀) = (3b/16, 1/4, 32b)`
(`not_fStarB_iff_isThinBand`). -/
def IsThinBand (M : ContMetric d) (α ζ R₀ b₁ b₂ C₀ : ℝ) (j : ℤ) : Prop :=
  volume (Icc (b₁ * Hull.rScale α R₀ j) (b₂ * Hull.rScale α R₀ j) ∩
    Hull.bigSphereRadii M 0 (C₀ * α ^ ζ * Hull.rScale α R₀ j)) = 0

section Statements2

variable [NeZero d]

open Classical in
/-- **Proposition B10.1 (absence of many thin bands (4.11)).** For every metric family `(D', Dm)` tied to the marks
(`IsEnvMetricFamily`) and all `0 < b₁ < b₂`, `C₀, ζ > 0`, `L_f ≥ 0`, `δ, B > 0`, there is `α₁ > 0` such that for every
`α ∈ (0, α₁]` there is `C ≥ 0` with
`P_*[#{0 ≤ j < n : E_j(Dm ω f)} ≥ δn] ≤ C α^{Bn}` for every `n ≥ 1`, every deterministic `R₀ > 0` and every
deterministic continuous `f` with `|f| ≤ L_f` (outer measure; `E_j = IsThinBand … j`). Sources of the proof (blueprint B
§B10): `MarksBufferedStatement` (cause (iii)), `EnvelopeStatement` (cause (i) and the location of the hull spheres),
B3.6 and B3.8 (PB3, PB48: causes (ii) and the duration bound), PB7's (M3) for `D'` (`M3_thin`, `M3_lowMark`,
`M3_dDiam`), PA-1's (2.6) (`Hull.thinBand_count`, `Hull.Ioi_subset_iUnion_image_escLevel`), and the Weyl comparison of
`IsEnvMetricFamily` for general `f`. -/
def ThinBandStatement (d : ℕ) [NeZero d] (ξ a γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  ∀ (D' : envSpace d → ContMetric d) (Dm : envSpace d → C(Rd d, ℝ) → ContMetric d),
    IsEnvMetricFamily d ξ a γ L D' Dm →
    ∀ b₁ b₂ C₀ ζ Lf δ B : ℝ, 0 < b₁ → b₁ < b₂ → 0 < C₀ → 0 < ζ → 0 ≤ Lf → 0 < δ → 0 < B →
      ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ α : ℝ, 0 < α → α ≤ α₁ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
          palmLaw d a ξ (Field.residualLaw d)
              {ω | δ * n ≤ ((Finset.range n).filter fun j : ℕ =>
                IsThinBand (Dm ω f) α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card} ≤
            ENNReal.ofReal (C * α ^ (B * n))

/-! ### Proposition B11.1 -/

/-- **Proposition B11.1 (= paper Proposition 5.1)**, exactly PC7's `Prop51Input d γ ξ D p` (drift `a = d/γ − γ/2`,
`P_* = palmLaw d a ξ (residualLaw d)`, metric `envMetric D γ a ξ e f`, weights `vWeight … R₀ b j 0`). -/
abbrev RootedProductStatement (d : ℕ) [NeZero d] (γ ξ : ℝ) (D : DistRd d → ContMetric d) (p : ℝ) : Prop :=
  Prop51Input d γ ξ D p

end Statements2

/-! ### Chaining lemmas -/

/-- PB7's agreement hypothesis (`hagree` of `Marks.ae_envMark_eq_cellMark_of_agree`: internal metrics of `D' ω` on open
sets in `{|x| ≥ e^s ρ/20}` equal those of `L(h + weightAt s)`, for all `s`), with length and properness, gives the (M3)
link `IsCellMarkMetric`. -/
theorem IsCellMarkMetric.of_agree [NeZero d] {ξ Q a γ : ℝ} {D L : DistRd d → ContMetric d} (hQ : a + γ = Q)
    (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) {D' : envSpace d → ContMetric d}
    (hagree : ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), ∀ (s : ℝ) (V : Set (Rd d)), IsOpen V →
      V ⊆ {x | Real.exp s * (2 * Marks.cutR) ≤ ‖x‖} →
      (D' ω).internal V = (L (addFun (Field.envField a ω) (Marks.weightAt γ a s))).internal V)
    (hlen : ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), (D' ω).IsLength)
    (hprop : ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), ProperSpace (D' ω).Space) :
    IsCellMarkMetric d ξ a γ L D' :=
  ⟨Marks.ae_envMark_eq_cellMark_of_agree a γ hQ hL hD D' hagree, hlen, hprop⟩

/-- **Envelopes for the perturbed normalized metric** (blueprint B §B10 "General f", §B11 "Geometry at a good index"):
`EnvelopeGeometryStatement` and the Weyl comparison of `IsEnvMetricFamily` give, `P₀`-a.s. for every `u`, with
`J_{t(u)} = e^{ξu} J₀` (`jInt_tClock`): `e^{ξu} ≤ e^{ξc} R(u) Dm_f(0, q)` for `|q| ≥ e^{t(u) + c_E}`, and
`B^E(0, e^{t(u) − c_E}) ⊆ H•_ρ(0; Dm_f)` whenever `e^{ξc} e^{ξu} R(u) ≤ ρ` (`|f| ≤ c`). -/
theorem EnvelopeGeometryStatement.pert [NeZero d] {ξ a γ : ℝ} {L : DistRd d → ContMetric d} (hξ : 0 < ξ)
    (ha : 0 < a) (hG : EnvelopeGeometryStatement d ξ a γ L) {D' : envSpace d → ContMetric d}
    {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} (hF : IsEnvMetricFamily d ξ a γ L D' Dm) :
    ∃ cE : ℝ, 0 ≤ cE ∧ ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
      ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), ∀ u : ℝ,
        (∀ q : Rd d, Real.exp (tClock ξ a ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤
            ENNReal.ofReal (Real.exp (ξ * c)) * envR L a γ ξ ω u * ENNReal.ofReal ((Dm ω f).1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal (Real.exp (ξ * c)) * ENNReal.ofReal (Real.exp (ξ * u)) * envR L a γ ξ ω u ≤
            ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ a ω u - cE)) ⊆ Hull.hullClosed (Dm ω f) 0 ρ) := by
  obtain ⟨cE, hcE, hG'⟩ := hG
  refine ⟨cE, hcE, fun f c hf => ?_⟩
  filter_upwards [hG' D' hF.toIsCellMarkMetric, hF.weyl f c hf, ae_goodSet a (Field.residualLaw d)]
    with ω h1 h2 hω u
  have hJ0 : 0 < jInt ξ ω 0 := jInt_pos hξ ha hω 0
  have hJt : jInt ξ ω (tClock ξ a ω u) = Real.exp (ξ * u) * jInt ξ ω 0 := jInt_tClock hξ ha hω u
  have hJ0ne : ENNReal.ofReal (jInt ξ ω 0) ≠ 0 := (ENNReal.ofReal_pos.2 hJ0).ne'
  set R := envR L a γ ξ ω u with hR
  set E := ENNReal.ofReal (Real.exp (ξ * c)) with hE
  obtain ⟨hb1, hb2⟩ := h1 u
  refine ⟨fun q hq => ?_, fun ρ hρ => ?_⟩
  · have key := hb1 q hq
    rw [hJt, ENNReal.ofReal_mul (Real.exp_pos _).le] at key
    have hD'le : ENNReal.ofReal ((D' ω).1 (0, q)) ≤
        ENNReal.ofReal (jInt ξ ω 0) * (E * ENNReal.ofReal ((Dm ω f).1 (0, q))) := by
      rw [hE, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hJ0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (h2 0 q).2
      nlinarith
    have h3 : ENNReal.ofReal (jInt ξ ω 0) * ENNReal.ofReal (Real.exp (ξ * u)) ≤
        ENNReal.ofReal (jInt ξ ω 0) * (E * R * ENNReal.ofReal ((Dm ω f).1 (0, q))) := by
      calc ENNReal.ofReal (jInt ξ ω 0) * ENNReal.ofReal (Real.exp (ξ * u))
          = ENNReal.ofReal (Real.exp (ξ * u)) * ENNReal.ofReal (jInt ξ ω 0) := mul_comm _ _
        _ ≤ R * ENNReal.ofReal ((D' ω).1 (0, q)) := key
        _ ≤ R * (ENNReal.ofReal (jInt ξ ω 0) * (E * ENNReal.ofReal ((Dm ω f).1 (0, q)))) :=
          mul_le_mul_right hD'le R
        _ = ENNReal.ofReal (jInt ξ ω 0) * (E * R * ENNReal.ofReal ((Dm ω f).1 (0, q))) := by ring
    exact (ENNReal.mul_le_mul_iff_right hJ0ne ENNReal.ofReal_ne_top).1 h3
  · -- the radius for `D'` and the comparison of hulls
    set ρ' := jInt ξ ω 0 * Real.exp (-(ξ * c)) * ρ with hρ'
    have hpos : 0 ≤ jInt ξ ω 0 * Real.exp (-(ξ * c)) := mul_nonneg hJ0.le (Real.exp_pos _).le
    have hJR : ENNReal.ofReal (jInt ξ ω (tClock ξ a ω u)) * R ≤ ENNReal.ofReal ρ' := by
      have hEE : ENNReal.ofReal (jInt ξ ω 0 * Real.exp (-(ξ * c))) * E = ENNReal.ofReal (jInt ξ ω 0) := by
        rw [hE, ← ENNReal.ofReal_mul hpos, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      calc ENNReal.ofReal (jInt ξ ω (tClock ξ a ω u)) * R
          = ENNReal.ofReal (jInt ξ ω 0) * ENNReal.ofReal (Real.exp (ξ * u)) * R := by
            rw [hJt, mul_comm (Real.exp (ξ * u)), ENNReal.ofReal_mul hJ0.le]
        _ = ENNReal.ofReal (jInt ξ ω 0 * Real.exp (-(ξ * c))) * (E * ENNReal.ofReal (Real.exp (ξ * u)) * R) := by
            rw [← hEE]; ring
        _ ≤ ENNReal.ofReal (jInt ξ ω 0 * Real.exp (-(ξ * c))) * ENNReal.ofReal ρ := mul_le_mul_right hρ _
        _ = ENNReal.ofReal ρ' := by rw [hρ', ← ENNReal.ofReal_mul hpos]
    refine (hb2 ρ' hJR).trans ?_
    have hle : ∀ x z, (Dm ω f).1 (x, z) ≤ (Real.exp (ξ * c) / jInt ξ ω 0) * (D' ω).1 (x, z) := fun x z => by
      rw [div_mul_eq_mul_div, le_div_iff₀ hJ0]
      have := (h2 x z).1
      linarith
    have hsub := Hull.hullClosed_subset_of_le_mul (div_nonneg (Real.exp_pos _).le hJ0.le) hle 0 ρ'
    have hρρ : Real.exp (ξ * c) / jInt ξ ω 0 * ρ' = ρ := by
      rw [hρ']
      field_simp
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [hρρ] at hsub

/-- `¬ F_*^{(b)}(0, j)` (PA-2's `FStarB` at the root) is the thin-band event at index `j − 1` with
`(b₁, b₂, C₀) = (3b/16, 1/4, 32b)` (blueprint B §B13 item 12; `u_j = α^ζ r_{j−1}`). -/
theorem not_fStarB_iff_isThinBand {M : ContMetric d} {α ζ R₀ b : ℝ} (hα : 0 < α) (j : ℤ) :
    ¬ Graph.FStarB M α ζ R₀ b j 0 ↔ IsThinBand M α ζ R₀ (3 * b / 16) (1 / 4) (32 * b) (j - 1) := by
  unfold Graph.FStarB IsThinBand
  rw [Hull.uScale_eq hα j, not_lt, nonpos_iff_eq_zero]
  have e1 : 3 * b * Hull.rScale α R₀ (j - 1) / 16 = 3 * b / 16 * Hull.rScale α R₀ (j - 1) := by ring
  have e2 : Hull.rScale α R₀ (j - 1) / 4 = 1 / 4 * Hull.rScale α R₀ (j - 1) := by ring
  have e3 : 32 * b * (α ^ ζ * Hull.rScale α R₀ (j - 1)) = 32 * b * α ^ ζ * Hull.rScale α R₀ (j - 1) := by ring
  rw [e1, e2, e3]

/-- The thin-band event is monotone in the threshold `C₀` (a larger threshold makes thinness easier). -/
theorem IsThinBand.mono_C₀ {M : ContMetric d} {α ζ R₀ b₁ b₂ C₀ C₀' : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀)
    (hC : C₀ ≤ C₀') {j : ℤ} (h : IsThinBand M α ζ R₀ b₁ b₂ C₀ j) : IsThinBand M α ζ R₀ b₁ b₂ C₀' j := by
  unfold IsThinBand at h ⊢
  refine measure_mono_null ?_ h
  rintro v ⟨hv1, hv2⟩
  refine ⟨hv1, ?_⟩
  have hv2' : C₀' * α ^ ζ * Hull.rScale α R₀ j < Hull.dDiam M (Hull.hullSphere M 0 v) := hv2
  have hpos : 0 ≤ α ^ ζ * Hull.rScale α R₀ j :=
    mul_nonneg (Real.rpow_nonneg hα.le ζ) (Hull.rScale_pos hα hR₀ j).le
  show C₀ * α ^ ζ * Hull.rScale α R₀ j < Hull.dDiam M (Hull.hullSphere M 0 v)
  have : C₀ * α ^ ζ * Hull.rScale α R₀ j ≤ C₀' * α ^ ζ * Hull.rScale α R₀ j := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hC hpos
  exact lt_of_le_of_lt this hv2'

end ConformalDimension.Radial
