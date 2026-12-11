import PositiveQMetric.S18.O1CertS

/-!
# O1-CertS split: Lemma 13.28's construction = per-realization build (A) + uniform quantitative events (B)

`O1CertSConstructInput` (`S18/O1CertS.lean`) is split into exactly two named Props, joined by three concrete,
template-free families of events (in raw units `s_R(w) = c(R)·e^{ξ h_R(w)}`, at scale `R = 64^J`, centre `w`):

* `o1InvModEvent` — the **inverse modulus** of `D` and `E` over ALL pairs of a window (paper Lemma 13.2,
  2818–2853: "the identity from `D` to the Euclidean metric is Hölder"; 4144 "inverse-modulus");
* `o1PairEvent` — **upper costs only at fixed deterministic points**: a confined `E`-route of length `≤ M·s_R(w)`
  between two FIXED points inside a FIXED connected open domain (paper 163–165: "every fixed deterministic pair has
  finite internal distance in every fixed connected open domain containing it"). No upper bound over all pairs is
  ever asked (singular points, paper 106, 2333–2362);
* `o1DensEvent` — the **annular event** of Lemma 13.23 (4144, 3823–3846): from a FIXED finite menu of annuli of
  radii `≤ r₁`, every point of the window lies in the inner holes of `N` successful annuli with disjoint working
  sets. Success (`O1AnnSucc`, at the local raw unit `s` of the annulus) = every crossing arm has `E`-length
  `≥ a·s` (the strict crossing test), the fixed anchors are joined in the working set at cost `≤ H·s` (the anchored
  core), and every crossing arm reaches every anchor in the working set at cost `≤ C₀·len + H·s` (the connector).

The two Props:

* **(A) `O1BuildInput`** — the per-realization construction (Prop. 13.19 with Lemmas 13.21–13.23 under the
  `f ≤ 0` convention `O1BoxConv`, 4144–4160), run on these events: after the geometry, the shift `σ`, the mark
  scale `β`, the inverse modulus, the anchor pattern `E0`, the annular constants, the menu and the fixed pairs
  with their bounds, a FINITE family of C7 templates certifies almost surely on marks ∩ scale ∩ events. The
  upper costs of the construction are routed through the fixed menu anchors and fixed pairs, so the family depends
  only on these quantitative data (4145–4147: "its quantitative constants give … a deterministic bound").
* **(B) `O1FamilyInput`** — uniformity in `j` and `z` (4161–4166): the three event families have probability
  `≥ 1 − q` at every scale and centre, for suitable constants.

`o1certs_construct_of_split : O1BuildInput … → O1FamilyInput … → 0 < η → O1CertSConstructInput … η …`.

**(A) is split again (§4)** for parallel work: **(A1) `O1BuildRobustInput`** — the per-realization construction
with strict reserves, giving a `Λ`-bounded template (`O1TplBnd`) every κ-close admissible modification
(`O1TplClose`) of which is certified — and **(A2) `O1FinInput`** — the deterministic discretization: finitely many
admissible templates, depending only on `(Λ, κ)`, form a κ-net of the `Λ`-bounded templates. `o1build_of_split :
(A1) → (A2) → (A)`, and `o1certs_target_of_split3 : (A1) → (A2) → (B) → O1CertInputC7rS` for all inputs.

**Why (B) in this form (the shortest to prove in Lean).** (B) mentions no template, certificate, coupling or limit
law. Each family is a standard uniform-in-scale tail: the inverse modulus from Lemma 13.2's negative moments and
grid union bounds (`o1certs_cross` already proves crossing tails uniform in scale); fixed-pair confined upper
costs from the point upper tails (`t18pdcr_upper_c`-type); the annular density from the per-annulus success
probability (crossing lower tails, fixed-pair upper tails, connectors) and decoupling across nested scales.
Lemma 13.27's route (4161–4163) would need enhanced convergent couplings of weak-metric laws, limit pairs with their
compact arm classes, measurable working events and Lemma 13.25's transfer — none of which is in Lean.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The quantitative events -/

/-- An **inverse modulus**: monotone and positive on `(0, ∞)`. -/
def O1InvModulus (ωlo : ℝ → ℝ) : Prop :=
  Monotone ωlo ∧ ∀ t, 0 < t → 0 < ωlo t

/-- **The inverse-modulus event** at scale `R = 64^J`, centre `w`, window of cubical radius `Rw·R`: the `D`- and
`E`-distances of every pair of the window are at least `ωlo(|x − y|/R)·s_R(w)`. -/
def o1InvModEvent (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ωlo : ℝ → ℝ) (Rw : ℝ) (J : ℤ)
    (w : Space p.d) : Set (Distribution p.d) :=
  {h | ∀ x y : Space p.d, cubicalRadius (x - w) ≤ Rw * (64 : ℝ) ^ J →
    cubicalRadius (y - w) ≤ Rw * (64 : ℝ) ^ J →
    ENNReal.ofReal (ωlo (cubicalRadius (x - y) / (64 : ℝ) ^ J) *
        i11RawUnit p c ((64 : ℝ) ^ J) w h) ≤ i11Metric D h (x, y) ∧
    ENNReal.ofReal (ωlo (cubicalRadius (x - y) / (64 : ℝ) ^ J) *
        i11RawUnit p c ((64 : ℝ) ^ J) w h) ≤ i11Metric E h (x, y)}

/-- A **confined route**: a path of the metric `A` from `x` to `y` inside `S`, of length at most `L`. -/
def O1Route {d : ℕ} (A : ExtMetric (Space d)) (S : Set (Space d)) (x y : Space d) (L : ℝ≥0∞) : Prop :=
  ∃ γ : Path (A.pt x) (A.pt y), (∀ t, A.val (γ t) ∈ S) ∧ LQGMetric.MetricGeometry.pathLength γ ≤ L

/-- **The fixed-pair upper event**: a confined `E`-route between the placed fixed points `x, y` inside the placed
fixed domain `V`, of length at most `M·s_R(w)` (placement `t18o1Pt w R`, `R = 64^J`). -/
def o1PairEvent (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (V : Set (Space p.d)) (x y : Space p.d) (M : ℝ)
    (J : ℤ) (w : Space p.d) : Set (Distribution p.d) :=
  {h | O1Route (i11Metric E h) (t18o1Pt w ((64 : ℝ) ^ J) '' V) (t18o1Pt w ((64 : ℝ) ^ J) x)
    (t18o1Pt w ((64 : ℝ) ^ J) y) (ENNReal.ofReal (M * i11RawUnit p c ((64 : ℝ) ^ J) w h))}

/-- The working set of the annulus of centre `x₀` and radius `ρ` (the band `ρ ≤ |· − x₀| ≤ 2ρ` with clearance). -/
def o1Work {d : ℕ} (x₀ : Space d) (ρ : ℝ) : Set (Space d) :=
  {v | ρ / 2 < cubicalRadius (v - x₀) ∧ cubicalRadius (v - x₀) < 3 * ρ}

/-- A **crossing arm** of the annulus `(x₀, ρ)` for the metric `A`: a finite-length `A`-curve in the band
`ρ ≤ |· − x₀| ≤ 2ρ` joining its two boundary levels, in either orientation (S11's `B_IsArm`, cubical levels). -/
def O1Crosses {d : ℕ} (A : ExtMetric (Space d)) (x₀ : Space d) (ρ : ℝ) (P : ℝ → Space d) (a b : ℝ) :
    Prop :=
  A.IsCurve P a b ∧ A.len P a b < ∞ ∧
    MapsTo P (Icc a b) {v | ρ ≤ cubicalRadius (v - x₀) ∧ cubicalRadius (v - x₀) ≤ 2 * ρ} ∧
    ((cubicalRadius (P a - x₀) = ρ ∧ cubicalRadius (P b - x₀) = 2 * ρ) ∨
      (cubicalRadius (P b - x₀) = ρ ∧ cubicalRadius (P a - x₀) = 2 * ρ))

/-- **A successful annulus** `(x₀, ρ)` with anchors `Anc`, local unit `s` and constants `(a, C₀, H)`: the strict
crossing test (every crossing arm has length `≥ a·s`), the anchored core (anchors pairwise joined in the working
set at cost `≤ H·s`), and the connector (every crossing arm reaches every anchor in the working set at cost
`≤ C₀·len + H·s`). Paper 3823–3846 (Lemma 13.23's successful clipped and anchored annuli). -/
def O1AnnSucc {d : ℕ} (A : ExtMetric (Space d)) (x₀ : Space d) (ρ : ℝ) (Anc : Set (Space d))
    (s a C₀ H : ℝ) : Prop :=
  (∀ (P : ℝ → Space d) (a' b' : ℝ), O1Crosses A x₀ ρ P a' b' →
      ENNReal.ofReal (a * s) ≤ A.len P a' b') ∧
    (∀ q ∈ Anc, ∀ q' ∈ Anc, O1Route A (o1Work x₀ ρ) q q' (ENNReal.ofReal (H * s))) ∧
    (∀ (P : ℝ → Space d) (a' b' : ℝ), O1Crosses A x₀ ρ P a' b' → ∀ q ∈ Anc, ∃ t ∈ Icc a' b',
      O1Route A (o1Work x₀ ρ) (P t) q
        (ENNReal.ofReal C₀ * A.len P a' b' + ENNReal.ofReal (H * s)))

/-- **The annular event** for the menu `menu : Fin n → (centre, radius)` in unit coordinates, the anchor pattern
`E0` (anchors `x₀ + ρ·e`, `e ∈ E0`), multiplicity `N` and window `Rw`, placed at `(64^J, w)`: every point of the
window lies in the inner holes of `N` menu annuli with pairwise disjoint working sets, all successful for the
`E`-metric at their own local raw unit. -/
def o1DensEvent (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (a C₀ H : ℝ) (n : ℕ)
    (menu : Fin n → Space p.d × ℝ) (E0 : Finset (Space p.d)) (N : ℕ) (Rw : ℝ) (J : ℤ)
    (w : Space p.d) : Set (Distribution p.d) :=
  {h | ∀ x : Space p.d, cubicalRadius x ≤ Rw → ∃ ann : Fin N → Fin n,
    (∀ i, cubicalRadius (x - (menu (ann i)).1) < (menu (ann i)).2) ∧
    Pairwise (fun i k => Disjoint (o1Work (menu (ann i)).1 (menu (ann i)).2)
      (o1Work (menu (ann k)).1 (menu (ann k)).2)) ∧
    ∀ i, O1AnnSucc (i11Metric E h) (t18o1Pt w ((64 : ℝ) ^ J) (menu (ann i)).1)
      ((64 : ℝ) ^ J * (menu (ann i)).2)
      ((fun e => t18o1Pt w ((64 : ℝ) ^ J) ((menu (ann i)).1 + (menu (ann i)).2 • e)) '' (E0 : Set (Space p.d)))
      (i11RawUnit p c ((64 : ℝ) ^ J * (menu (ann i)).2) (t18o1Pt w ((64 : ℝ) ^ J) (menu (ann i)).1) h)
      a C₀ H}

/-! ## §2. The two named Props -/

/-- **(A) The per-realization construction** (Lemma 13.28, 4144–4160, under `O1BoxConv`). The geometry (`θa`,
`r₀`, label offsets `v`, reserve `ρ'`, boxes `u`, `θb`, shift threshold `σR`, window `Rw`) first; then for every
shift `σ ≥ σR`, mark scale `β > 0` and inverse modulus `ωlo`, an anchor pattern `E0`; for all annular constants
`(a, C₀, H)` a multiplicity `N` and a maximal radius `r₁`; for every menu of radii `≤ r₁` finitely many fixed
pairs in fixed domains; and for all bounds on those pairs, a finite family of C7 templates (each carrying its own
record, agreeing with `K₀` except in `b'`, `rG`, under the repaired contract) such that for every capped level `j`
and centre `z`, almost surely (outer measure `0`) a realization in marks ∩ scale ∩ inverse modulus ∩ annular event
∩ fixed-pair event at the placement `(64^{j+σ}, z + v(j+σ))` has a Definition 13.24 certificate for one placed
template. -/
def O1BuildInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ)
    (K₀ : T18C7Consts) : Prop :=
  ∃ (θa r₀ : ℝ) (v : ℤ → Space p.d) (ρ' : ℝ) (m : ℕ) (u : Fin m → Space p.d) (θb : ℝ) (σR : ℤ)
    (Rw : ℝ),
    0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧ (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
    0 < ρ' ∧ ρ' < 1 ∧ 0 < θb ∧ 0 < Rw ∧
    ∀ σ : ℤ, σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ ωlo : ℝ → ℝ, O1InvModulus ωlo →
    ∃ E0 : Finset (Space p.d), (∀ e ∈ E0, 1 / 2 < cubicalRadius e ∧ cubicalRadius e < 3) ∧
    ∀ a C₀ H : ℝ, 0 < a → 0 < C₀ → 0 < H →
    ∃ (N : ℕ) (r₁ : ℝ), 0 < r₁ ∧
    ∀ (n : ℕ) (menu : Fin n → Space p.d × ℝ), (∀ i, 0 < (menu i).2 ∧ (menu i).2 ≤ r₁) →
    ∃ (L : ℕ) (pr : Fin L → Set (Space p.d) × Space p.d × Space p.d),
      (∀ l, IsOpen (pr l).1 ∧ IsConnected (pr l).1 ∧ Bornology.IsBounded (pr l).1 ∧
        (pr l).2.1 ∈ (pr l).1 ∧ (pr l).2.2 ∈ (pr l).1) ∧
    ∀ Ml : Fin L → ℝ,
    ∃ T : ℕ → T18C7Consts × (T18O1Template p.d × Set (Space p.d)),
      (range T).Finite ∧ (∀ k, O1CertOKC7rS K₀ (T k)) ∧
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p (o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j ∩
          o1certsScaleEvent p E c (o1placedCen v u) θb β σ (z + v (j + σ)) z j ∩
          o1InvModEvent p D E c ωlo Rw (j + σ) (z + v (j + σ)) ∩
          o1DensEvent p E c a C₀ H n menu E0 N Rw (j + σ) (z + v (j + σ)) ∩
          (⋂ l, o1PairEvent p E c (pr l).1 (pr l).2.1 (pr l).2.2 (Ml l) (j + σ) (z + v (j + σ))) ∩
          {h | ¬ ∃ k, O1RealCertAt D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
            (o1certPlaceC7S p.ξ.1 c c₁ (T k) (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h}) = 0

/-- (B1) **Inverse-modulus tails**, uniform in scale and centre. -/
def O1InvModTails (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) : Prop :=
  ∀ Rw : ℝ, 0 < Rw → ∀ q : ℝ, 0 < q → ∃ ωlo : ℝ → ℝ, O1InvModulus ωlo ∧
    ∀ (J : ℤ) (w : Space p.d), i11Law p (o1InvModEvent p D E c ωlo Rw J w)ᶜ ≤ ENNReal.ofReal q

/-- (B2) **Fixed-pair upper tails**, uniform in scale and centre, for every finite list of fixed pairs in fixed
bounded connected open domains. -/
def O1PairTails (p : Parameters) (E : Rule p) (c : ℝ → ℝ) : Prop :=
  ∀ (L : ℕ) (pr : Fin L → Set (Space p.d) × Space p.d × Space p.d),
    (∀ l, IsOpen (pr l).1 ∧ IsConnected (pr l).1 ∧ Bornology.IsBounded (pr l).1 ∧
      (pr l).2.1 ∈ (pr l).1 ∧ (pr l).2.2 ∈ (pr l).1) →
    ∀ q : ℝ, 0 < q → ∃ Ml : Fin L → ℝ, ∀ (J : ℤ) (w : Space p.d),
      i11Law p (⋂ l, o1PairEvent p E c (pr l).1 (pr l).2.1 (pr l).2.2 (Ml l) J w)ᶜ ≤ ENNReal.ofReal q

/-- (B3) **The annular event** (annular density with successful anchored annuli), uniform in scale and centre:
for every anchor pattern there are annular constants such that, for every multiplicity, window and maximal radius,
some finite menu of radii `≤ r₁` makes the annular event fail with probability `≤ q`. -/
def O1AnnularInput (p : Parameters) (E : Rule p) (c : ℝ → ℝ) : Prop :=
  ∀ E0 : Finset (Space p.d), (∀ e ∈ E0, 1 / 2 < cubicalRadius e ∧ cubicalRadius e < 3) →
    ∃ a C₀ H : ℝ, 0 < a ∧ 0 < C₀ ∧ 0 < H ∧
      ∀ (N : ℕ) (Rw r₁ q : ℝ), 0 < Rw → 0 < r₁ → 0 < q →
        ∃ (n : ℕ) (menu : Fin n → Space p.d × ℝ), (∀ i, 0 < (menu i).2 ∧ (menu i).2 ≤ r₁) ∧
          ∀ (J : ℤ) (w : Space p.d),
            i11Law p (o1DensEvent p E c a C₀ H n menu E0 N Rw J w)ᶜ ≤ ENNReal.ofReal q

/-- **(B) The uniform quantitative events** (the finite family uniformly in `j` and `z`, 4161–4166): inverse
modulus, fixed-pair upper costs and the annular event, each with tails uniform in scale and centre. -/
def O1FamilyInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) : Prop :=
  O1InvModTails p D E c ∧ O1PairTails p E c ∧ O1AnnularInput p E c

/-- (A) for every input of field 4's O1 gate (the binders of `T18F4O1C7`). -/
def O1BuildInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    O1BuildInput p D E c c₁ ARev pRev b₂ K₀

/-- (B) for every input of field 4's O1 gate. -/
def O1FamilyInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ b₂ : ℝ, T18PDaRange p D E b₂ →
    O1FamilyInput p D E c

/-! ## §3. The reduction -/

/-- **The split is sufficient**: (A) and (B) give the named hypothesis of O1-CertS at every `η > 0`. Each of the
three event families is charged `η/3`; (A)'s null set does the rest. -/
theorem o1certs_construct_of_split {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ : ℝ}
    {K₀ : T18C7Consts} (HA : O1BuildInput p D E c c₁ ARev pRev b₂ K₀) (HB : O1FamilyInput p D E c)
    {η : ℝ} (hη : 0 < η) : O1CertSConstructInput p D E c c₁ ARev pRev b₂ η K₀ := by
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
  obtain ⟨T, hTfin, hTok, hT0⟩ := HC4 Ml
  refine ⟨T, hTfin, hTok, fun j hj z => ?_⟩
  set Mk := o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j
  set Sc := o1certsScaleEvent p E c (o1placedCen v u) θb β σ (z + v (j + σ)) z j
  set I := o1InvModEvent p D E c ωlo Rw (j + σ) (z + v (j + σ))
  set Dn := o1DensEvent p E c a C₀ H n menu E0 N Rw (j + σ) (z + v (j + σ))
  set Pr := ⋂ l, o1PairEvent p E c (pr l).1 (pr l).2.1 (pr l).2.2 (Ml l) (j + σ) (z + v (j + σ))
  set Nc := {h | ¬ ∃ k, O1RealCertAt D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
    (o1certPlaceC7S p.ξ.1 c c₁ (T k) (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h}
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

/-- **The split for every input of field 4's O1 gate**: (A) and (B) give O1-CertS's named hypothesis for all
inputs. -/
theorem o1certs_construct_of_split_all (p : Parameters) (HA : O1BuildInputAll p)
    (HB : O1FamilyInputAll p) : O1CertSConstructInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η hη
  exact o1certs_construct_of_split (HA hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀)
    (HB hQ hD hDpre hE hEpre c hc b₂ hb₂) hη

/-- **The split gives the target**: (A) and (B) for all inputs give `O1CertInputC7rS` for all inputs of field 4's
O1 gate (`o1certs_holds_all`). -/
theorem o1certs_target_of_split (p : Parameters) (HA : O1BuildInputAll p) (HB : O1FamilyInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1certs_holds_all p (o1certs_construct_of_split_all p HA HB)


/-! ## §4. (A) = (A1) a robust per-realization certificate + (A2) a finite family -/

/-- **κ-closeness of C7 templates**, in the direction in which a Definition 13.24 certificate survives: a smaller
threshold `b'`, a larger restoration budget `rG`, larger working regions `B, W, U, Ui` and buffers, the other working
regions inside `{ρ > wm}`, a smaller arm collar `K` and smaller arm ends `A0, A1` (hence fewer eligible arms), and a
profile within `κ` in sup norm whose nonzero and positive sets lie within cubical distance `κ` of the old ones. -/
def O1TplClose {d : ℕ} (K₀ : T18C7Consts) (κ : ℝ)
    (τ τ' : T18C7Consts × (T18O1Template d × Set (Space d))) : Prop :=
  τ'.1.b' ≤ τ.1.b' ∧ τ.1.rG ≤ τ'.1.rG ∧
    τ.2.1.B ⊆ τ'.2.1.B ∧ τ.2.1.W ⊆ τ'.2.1.W ∧ τ.2.1.U ⊆ τ'.2.1.U ∧ τ.2.1.Ui ⊆ τ'.2.1.Ui ∧
    (∀ k, τ.2.1.buffers k ⊆ τ'.2.1.buffers k) ∧
    (∀ n i, τ'.2.1.other n i ⊆ {w | K₀.wm < cubicalRadius w}) ∧
    τ'.2.1.K ⊆ τ.2.1.K ∧ τ'.2.1.A0 ⊆ τ.2.1.A0 ∧ τ'.2.1.A1 ⊆ τ.2.1.A1 ∧
    (∀ x, |τ'.2.1.f x - τ.2.1.f x| ≤ κ) ∧
    (∀ x, τ'.2.1.f x ≠ 0 → ∃ y, cubicalRadius (x - y) ≤ κ ∧ τ.2.1.f y ≠ 0) ∧
    (∀ x, 0 < τ'.2.1.f x → ∃ y, cubicalRadius (x - y) ≤ κ ∧ 0 < τ.2.1.f y)

/-- **Λ-bounded C7 templates**: the repaired contract (`O1CertOKC7rS K₀`) with threshold `b' ≥ 1/Λ`, budget
`rG ≤ Λ`, a `Λ`-Lipschitz profile (cubical distance), buffers empty from index `Λ` on, and margins `1/Λ` in every
contract relation with a fixed set (the band, `W ⊂ {ρ < ρc}`, the profile's and the discount set's annulus) and
between the buffers and the discount set. -/
def O1TplBnd {d : ℕ} (K₀ : T18C7Consts) (Λ : ℝ)
    (τ : T18C7Consts × (T18O1Template d × Set (Space d))) : Prop :=
  O1CertOKC7rS K₀ τ ∧ 0 < Λ ∧ Λ⁻¹ ≤ τ.1.b' ∧ τ.1.rG ≤ Λ ∧
    (∀ x y, |τ.2.1.f x - τ.2.1.f y| ≤ Λ * cubicalRadius (x - y)) ∧
    (∀ k : ℕ, Λ ≤ k → τ.2.1.buffers k = ∅) ∧
    (∀ x ∈ τ.2.1.B ∪ τ.2.1.Bt ∪ τ.2.1.Ui,
      K₀.a_f + Λ⁻¹ ≤ cubicalRadius x ∧ cubicalRadius x ≤ K₀.b_f - Λ⁻¹) ∧
    (∀ x ∈ τ.2.1.W, cubicalRadius x ≤ K₀.ρc - Λ⁻¹) ∧
    (∀ x, τ.2.1.f x ≠ 0 → 1 + Λ⁻¹ ≤ cubicalRadius x ∧ cubicalRadius x ≤ K₀.ρc - Λ⁻¹) ∧
    (∀ x ∈ τ.2.2, 1 + Λ⁻¹ ≤ cubicalRadius x ∧ cubicalRadius x ≤ K₀.ρc - Λ⁻¹) ∧
    (∀ k, ∀ x ∈ τ.2.1.buffers k, ∀ y ∈ τ.2.2, Λ⁻¹ ≤ cubicalRadius (x - y))

/-- **(A1) The per-realization construction, robust form** (Prop. 13.19 with Lemmas 13.21–13.23 under
`O1BoxConv`, "with strict reserves", 4151–4160). The quantifier prefix is (A)'s; after the fixed-pair bounds, a
bound `Λ` and a tolerance `κ` (depending only on `σ, β` and the quantitative constants); then, for every capped
level `j` and centre `z`, almost surely (outer measure `0`) a realization in marks ∩ scale ∩ inverse modulus ∩
annular event ∩ fixed-pair event has a `Λ`-bounded template every κ-close admissible modification of which has a
Definition 13.24 certificate at the placement (the strict reserves absorb the modification, as in 4157–4158: "using
only part of the strict reserves"). -/
def O1BuildRobustInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ)
    (K₀ : T18C7Consts) : Prop :=
  ∃ (θa r₀ : ℝ) (v : ℤ → Space p.d) (ρ' : ℝ) (m : ℕ) (u : Fin m → Space p.d) (θb : ℝ) (σR : ℤ)
    (Rw : ℝ),
    0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧ (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
    0 < ρ' ∧ ρ' < 1 ∧ 0 < θb ∧ 0 < Rw ∧
    ∀ σ : ℤ, σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ ωlo : ℝ → ℝ, O1InvModulus ωlo →
    ∃ E0 : Finset (Space p.d), (∀ e ∈ E0, 1 / 2 < cubicalRadius e ∧ cubicalRadius e < 3) ∧
    ∀ a C₀ H : ℝ, 0 < a → 0 < C₀ → 0 < H →
    ∃ (N : ℕ) (r₁ : ℝ), 0 < r₁ ∧
    ∀ (n : ℕ) (menu : Fin n → Space p.d × ℝ), (∀ i, 0 < (menu i).2 ∧ (menu i).2 ≤ r₁) →
    ∃ (L : ℕ) (pr : Fin L → Set (Space p.d) × Space p.d × Space p.d),
      (∀ l, IsOpen (pr l).1 ∧ IsConnected (pr l).1 ∧ Bornology.IsBounded (pr l).1 ∧
        (pr l).2.1 ∈ (pr l).1 ∧ (pr l).2.2 ∈ (pr l).1) ∧
    ∀ Ml : Fin L → ℝ, ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p (o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j ∩
          o1certsScaleEvent p E c (o1placedCen v u) θb β σ (z + v (j + σ)) z j ∩
          o1InvModEvent p D E c ωlo Rw (j + σ) (z + v (j + σ)) ∩
          o1DensEvent p E c a C₀ H n menu E0 N Rw (j + σ) (z + v (j + σ)) ∩
          (⋂ l, o1PairEvent p E c (pr l).1 (pr l).2.1 (pr l).2.2 (Ml l) (j + σ) (z + v (j + σ))) ∩
          {h | ¬ ∃ τ, O1TplBnd K₀ Λ τ ∧ ∀ τ', O1CertOKC7rS K₀ τ' → O1TplClose K₀ κ τ τ' →
            O1RealCertAt D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
              (o1certPlaceC7S p.ξ.1 c c₁ τ' (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h}) = 0

/-- **(A2) The finite family** (deterministic discretization): for every bound `Λ` and tolerance `κ`, finitely
many admissible C7 templates such that every `Λ`-bounded template has a κ-close member. -/
def O1FinInput (d : ℕ) (K₀ : T18C7Consts) : Prop :=
  ∀ Λ κ : ℝ, 0 < Λ → 0 < κ → ∃ T : ℕ → T18C7Consts × (T18O1Template d × Set (Space d)),
    (range T).Finite ∧ (∀ k, O1CertOKC7rS K₀ (T k)) ∧
    ∀ τ, O1TplBnd K₀ Λ τ → ∃ k, O1TplClose K₀ κ τ (T k)

/-- (A1) for every input of field 4's O1 gate. -/
def O1BuildRobustInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    O1BuildRobustInput p D E c c₁ ARev pRev b₂ K₀

/-- **(A) from (A1) and (A2)**: the finite family of (A2) at (A1)'s bound and tolerance certifies wherever (A1)'s
robust template exists. -/
theorem o1build_of_split {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ : ℝ}
    {K₀ : T18C7Consts} (H1 : O1BuildRobustInput p D E c c₁ ARev pRev b₂ K₀) (H2 : O1FinInput p.d K₀) :
    O1BuildInput p D E c c₁ ARev pRev b₂ K₀ := by
  obtain ⟨θa, r₀, v, ρ', m, u, θb, σR, Rw, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, hRw, HC⟩ := H1
  refine ⟨θa, r₀, v, ρ', m, u, θb, σR, Rw, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, hRw,
    fun σ hσ β hβ ωlo hω => ?_⟩
  obtain ⟨E0, hE0, HC2⟩ := HC σ hσ β hβ ωlo hω
  refine ⟨E0, hE0, fun a C₀ H ha hC₀ hH => ?_⟩
  obtain ⟨N, r₁, hr₁, HC3⟩ := HC2 a C₀ H ha hC₀ hH
  refine ⟨N, r₁, hr₁, fun n menu hmenu => ?_⟩
  obtain ⟨L, pr, hpr, HC4⟩ := HC3 n menu hmenu
  refine ⟨L, pr, hpr, fun Ml => ?_⟩
  obtain ⟨Λ, κ, hΛ, hκ, HC5⟩ := HC4 Ml
  obtain ⟨T, hTfin, hTok, hTnet⟩ := H2 Λ κ hΛ hκ
  refine ⟨T, hTfin, hTok, fun j hj z => measure_mono_null ?_ (HC5 j hj z)⟩
  rintro h ⟨hg, hn⟩
  refine ⟨hg, fun ⟨τ, hτ, hrob⟩ => hn ?_⟩
  obtain ⟨k, hk⟩ := hTnet τ hτ
  exact ⟨k, hrob (T k) (hTok k) hk⟩

/-- **(A) from (A1) and (A2) for every input of field 4's O1 gate.** -/
theorem o1build_of_split_all (p : Parameters) (H1 : O1BuildRobustInputAll p)
    (H2 : ∀ K₀ : T18C7Consts, O1FinInput p.d K₀) : O1BuildInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀
  exact o1build_of_split (H1 hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀) (H2 K₀)

/-- **The three-part split gives the target**: (A1), (A2) and (B) for all inputs give `O1CertInputC7rS` for all
inputs of field 4's O1 gate. -/
theorem o1certs_target_of_split3 (p : Parameters) (H1 : O1BuildRobustInputAll p)
    (H2 : ∀ K₀ : T18C7Consts, O1FinInput p.d K₀) (HB : O1FamilyInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1certs_target_of_split p (o1build_of_split_all p H1 H2) HB

end PositiveQMetric

#print axioms PositiveQMetric.o1certs_construct_of_split
#print axioms PositiveQMetric.o1certs_construct_of_split_all
#print axioms PositiveQMetric.o1certs_target_of_split
#print axioms PositiveQMetric.o1build_of_split
#print axioms PositiveQMetric.o1build_of_split_all
#print axioms PositiveQMetric.o1certs_target_of_split3
