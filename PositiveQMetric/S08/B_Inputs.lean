import PositiveQMetric.S08.Depth
import PositiveQMetric.S08.CoreUnion

/-!
# Inputs of the backward prover PR-SV-08-B: conclusions of EARLIER §8 steps

Packet PR-SV-08-B proves `blueprint/SV-08.md` from its last step backward. When a step needs an
earlier §8 step that the forward prover PR-SV-08 has not finished, the earlier step's conclusion is
stated here as an exact named proposition (wording of the blueprint), and taken as a hypothesis.
None of them is a conclusion of SV-08.13 (the assembly), and none postulates a common core for the
assembled statement: each is the conclusion of one numbered earlier step, at one fixed depth or
cutoff, with the constants quantified as in the blueprint ("constants depend only on the standing
data, never on `(N,L)`, an outcome, the arms or the number of arms").

Shared abstract carriers (instantiated by the forward prover's concrete objects when bridged):

* `V : Set (Space d)` — the open working region of the buffered template;
* `Cross : PolygonalTrace (Space d) → Prop` — the optional prescribed coordinate crossing
  (`fun _ => True` when none is requested); it is a deterministic property of the core trace;
* `Arm N ω P` — `P : ℝ → Space d` is a crossing arm (on `[0,1]`) for the cutoff metric `D_N(ω)`;
* `len N ω P` — its `D_N`-length `len_{D_N}(P)`;
* `w N ω` — the cutoff density `e^{ξ X_N}` (as an `ℝ≥0∞`-valued weight) defining the §6 mass;
* `B R : ℕ → ℝ` — the §7 envelopes `B_n = R_n C_n` and `R_n` of (7.1);
* `E N ℓ` — the record event `E_{ℓ,N}` of SV-08.4 (independent of `L`);
* `Z N m` — the good-depth envelope `Z_{N,m}` of SV-08.7, defined on every outcome;
* `F N L` — the normalized fallback budget `F_{N,L}` of SV-08.10.

Attachments and cores are exact §6 polygonal presentations (`PolygonalTrace`), and masses are §6
union masses (`PolygonalTrace.mass`, XR-F11). An attaching *path* of `D_N`-length `ℓ` built from
polygonal good-edge near-minimizers and straight links (SV-08.5/SV-08.6, SV-08.13 last paragraph) is
recorded by its polygonal presentation `A`, whose union mass is at most `ℓ`, together with the point
`P t` of the arm and the target point `v` it joins: `A.trace ∪ {v}` is connected and contains `P t`
(when the arm already passes through `v`, `A` may be empty).
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type*}

/-- **Input from SV-08.4**, (8.3), paper text lines 1692–1701 (blueprint SV-08.4, "Conclusion"):
the records `E_{ℓ,N}` are Borel, and the least depth `M_{N,L} = armFirstGoodDepth N L (E N)` at which
every record from that depth through the cutoff holds (value `N+1` if none) satisfies
`P(M > m) ≤ C exp[-c m²/log(m+2)]` for `m ≥ L`, whenever `N ≥ L ≥ L₀`. -/
def S08DepthTailInput [MeasurableSpace Ω] (μ : Measure Ω) (E : ℕ → ℕ → Set Ω) (L₀ : ℕ) : Prop :=
  (∀ N ℓ, MeasurableSet (E N ℓ)) ∧
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N L m : ℕ, L₀ ≤ L → L ≤ N → L ≤ m →
    μ {ω | m < armFirstGoodDepth N L (E N) ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))

/-- **Input from SV-08.7**, envelope clause, paper text lines 1711–1716 (blueprint SV-08.7,
"Conclusion", second display): the envelope `Z_{N,m}` is defined and measurable on every outcome, and
`E Z_{N,m}^r ≤ e^{A_r (m+1)}` for every real `r > 0`, uniformly in `N ≥ m`. (Proved by the forward
prover as `goodDepth_envelope_moment` for `armGoodDepthEnvelope`, conditional on Lemma 2.5(1).) -/
def S08EnvelopeMomentInput [MeasurableSpace Ω] (μ : Measure Ω) (Z : ℕ → ℕ → Ω → ℝ≥0∞) : Prop :=
  (∀ N m, Measurable (Z N m)) ∧
  ∀ r : ℝ, 0 < r → ∃ A : ℝ, 0 ≤ A ∧ ∀ N m : ℕ, m ≤ N →
    (∫⁻ ω, Z N m ω ^ r ∂μ) ≤ ENNReal.ofReal (Real.exp (A * ((m : ℝ) + 1)))

/-- **Input from SV-08.7**, core clause, paper text lines 1711–1716 (blueprint SV-08.7,
"Conclusion"): on an outcome whose records hold from `m` through `N` (`L₀ ≤ m ≤ N`), the finite
connected polygonal graph `𝒦^{good}_{N,m} ⊂ V` contains every eligible vertex at depth `m`, contains
the requested coordinate crossing, and has mass at most `B_N Z_{N,m}`. The core is fixed
independently of the arms. -/
def S08GoodCoreInput (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (w : ℕ → Ω → Space d → ℝ≥0∞) (B : ℕ → ℝ) (E : ℕ → ℕ → Set Ω) (L₀ : ℕ)
    (Z : ℕ → ℕ → Ω → ℝ≥0∞) (Elig : ℕ → ℕ → Ω → Set (Space d))
    (good : ℕ → ℕ → Ω → PolygonalTrace (Space d)) : Prop :=
  ∀ N m : ℕ, L₀ ≤ m → m ≤ N → ∀ ω ∈ simultaneousArmRecords N (E N) m,
    (good N m ω).trace ⊆ V ∧ IsConnected (good N m ω).trace ∧
      Elig N m ω ⊆ (good N m ω).trace ∧ Cross (good N m ω) ∧
      (good N m ω).mass (w N ω) ≤ ENNReal.ofReal (B N) * Z N m ω

/-- **Input from SV-08.6**, paper text lines 1702–1710 (blueprint SV-08.6, "Conclusion"): there are
constants `C, c > 0` such that on an outcome whose records hold from `m` through `N`
(`L₀ ≤ m ≤ N`), for every finite-length crossing arm `P` there is a path inside `V` joining a point
of `P` to an eligible vertex at depth `m`, of length at most `C R_N 2^{-cm} len_{D_N}(P)`;
simultaneous over all arms on this fixed record outcome. The path is recorded by its polygonal
presentation (finite concatenation of polygonal good-edge paths and straight terminal links). -/
def S08RecordAttachmentInput (V : Set (Space d)) (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞) (w : ℕ → Ω → Space d → ℝ≥0∞) (R : ℕ → ℝ)
    (E : ℕ → ℕ → Set Ω) (L₀ : ℕ) (Elig : ℕ → ℕ → Ω → Set (Space d)) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ N m : ℕ, L₀ ≤ m → m ≤ N → ∀ ω ∈ simultaneousArmRecords N (E N) m, ∀ P, Arm N ω P →
    ∃ A : PolygonalTrace (Space d), A.trace ⊆ V ∧
      (∃ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ Elig N m ω, IsConnected (A.trace ∪ {v}) ∧ P t ∈ A.trace ∪ {v}) ∧
      A.mass (w N ω) ≤ ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (m : ℝ)))) * len N ω P

/-- **Input from SV-08.9**, (8.4), paper text lines 1720–1735 (blueprint SV-08.9, "Conclusion",
applied to `f = X_N` with the budget `F_{N,L}` of SV-08.10): there are `C, b > 0` such that for all
`N` and `L ≥ 1` and every outcome, a finite connected polygonal lattice graph
`𝒦^{fb}_{N,L} ⊂ V`, containing the requested crossing, has mass at most `B_N F_{N,L}`, and every
crossing arm attaches to it by a straight path at cost at most `C 2^{-bL} len_{D_N}(P)`. -/
def S08FallbackCoreInput (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop) (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞)
    (w : ℕ → Ω → Space d → ℝ≥0∞) (B : ℕ → ℝ)
    (fb : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (F : ℕ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ N L : ℕ, 1 ≤ L → ∀ ω,
    (fb N L ω).trace ⊆ V ∧ IsConnected (fb N L ω).trace ∧ Cross (fb N L ω) ∧
    (fb N L ω).mass (w N ω) ≤ ENNReal.ofReal (B N) * F N L ω ∧
    ∀ P, Arm N ω P →
      ∃ A : PolygonalTrace (Space d), A.trace ⊆ V ∧
        (∃ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ (fb N L ω).trace,
          IsConnected (A.trace ∪ {v}) ∧ P t ∈ A.trace ∪ {v}) ∧
        A.mass (w N ω) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(b * (L : ℝ)))) * len N ω P

/-- **Input from SV-08.10**, first display of its conclusion, paper text lines 1727–1735
(blueprint SV-08.10): `F_{N,L}` is measurable and, for every real `r > 0`,
`E F_{N,L}^r ≤ e^{A_r (N+L+1)}` for all `N` and `L ≥ 1`. (Proved by the forward prover as
`fallback_budget_moment` for `s08FallbackBudget`, conditional on Lemma 2.5(1) and (7.3).) -/
def S08FallbackMomentInput [MeasurableSpace Ω] (μ : Measure Ω) (F : ℕ → ℕ → Ω → ℝ≥0∞) : Prop :=
  (∀ N L, Measurable (F N L)) ∧
  ∀ r : ℝ, 0 < r → ∃ A : ℝ, 0 ≤ A ∧ ∀ N L : ℕ, 1 ≤ L →
    (∫⁻ ω, F N L ω ^ r ∂μ) ≤ ENNReal.ofReal (Real.exp (A * ((N : ℝ) + L + 1)))

end PositiveQMetric

/-! ### Cost-functional forms of the attachment inputs

The attachment clauses of SV-08.6 and SV-08.9 stated for an abstract attachment cost
`att N ω P S ∈ ℝ≥0∞` of the arm `P` to a target set `S` (for instance the actual internal set distance
`(D_N ω).internalSetDist V {points of P} S`, which is what the forward prover's SV-08.6 theorems bound),
assumed antitone in the target in the assembly. -/

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type*}

/-- **Input from SV-08.6** (cost form), paper text lines 1702–1710: there are `C, c > 0` such that on
an outcome whose records hold from `m` through `N` (`L₀ ≤ m ≤ N`), every finite-length crossing arm
attaches to the eligible vertices at depth `m` at cost at most `C R_N 2^{-cm} len_{D_N}(P)`;
simultaneous over all arms on this fixed record outcome. -/
def S08RecordAttachCostInput (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞) (R : ℕ → ℝ)
    (E : ℕ → ℕ → Set Ω) (L₀ : ℕ) (Elig : ℕ → ℕ → Ω → Set (Space d)) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ N m : ℕ, L₀ ≤ m → m ≤ N → ∀ ω ∈ simultaneousArmRecords N (E N) m, ∀ P, Arm N ω P →
    att N ω P (Elig N m ω) ≤ ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (m : ℝ)))) * len N ω P

/-- **Input from SV-08.9** (core clause), (8.4), paper text lines 1720–1735: for all `N`, `L ≥ 1`
and every outcome, the fallback lattice graph `𝒦^{fb}_{N,L} ⊂ V` is connected, contains the requested
crossing, and has mass at most `B_N F_{N,L}`. -/
def S08FallbackGraphInput (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (w : ℕ → Ω → Space d → ℝ≥0∞) (B : ℕ → ℝ)
    (fb : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (F : ℕ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ N L : ℕ, 1 ≤ L → ∀ ω,
    (fb N L ω).trace ⊆ V ∧ IsConnected (fb N L ω).trace ∧ Cross (fb N L ω) ∧
    (fb N L ω).mass (w N ω) ≤ ENNReal.ofReal (B N) * F N L ω

/-- **Input from SV-08.9** (attachment clause, cost form), paper text lines 1720–1735: there are
`C, b > 0` such that every crossing arm attaches to the fallback graph at cost at most
`C 2^{-bL} len_{D_N}(P)`, for all `N`, `L ≥ 1` and every outcome. -/
def S08FallbackAttachCostInput (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞)
    (fb : ℕ → ℕ → Ω → PolygonalTrace (Space d)) : Prop :=
  ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ N L : ℕ, 1 ≤ L → ∀ ω, ∀ P, Arm N ω P →
    att N ω P (fb N L ω).trace ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(b * (L : ℝ)))) * len N ω P

end PositiveQMetric
