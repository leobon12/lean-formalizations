import NonposCharge.Proofs.S11BindDefs

/-!
# `prop:binding`, second part: the 15 steps as propositions

| step | text | content |
|---|---|---|
| `Step01` | Step 1 | the arc `N` and the function `φ` of Step 5 |
| `Step02` | Step 2 | cells |
| `Step03` | Step 3 | the two connectors in a cell |
| `Step04` | Step 4 (i) | tube radius |
| `Step05` | Step 4 (ii) | wall thickness, `w`, `μ` |
| `Step06` | Step 4 (iv) | the number `M` |
| `Step07` | Step 4 (v) | cubical sets |
| `Step08` | Step 5 | the time of `P₀` in `int A` |
| `Step09` | Step 6 | long excursions |
| `Step10` | Step 7, (11.13) | contact with the network at a wall |
| `Step11` | Step 7 | Case 1 |
| `Step12` | Step 8, "Slabs before the mark", "Slabs after the mark" | the chain of slabs on one side |
| `Step13` | Step 8, "Passing the mark", "Conclusion" | Case 2 |
| `Step14` | Step 9, first part | a path which crosses no cell |
| `Step15` | Step 9, second part | Case 3 |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

/-- The arc `N`, parametrized by `D`-length, in the image `V₀` of `P₀`, and a function `φ` with `φ(N(r)) = r` which is a contraction along `P₀`. -/
def Step01 : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ (D : ExtMetric (Space d)), IsLocallyRegular D → ∀ (AP T₀ : ℝ) (P₀ : ℝ → Space d), InLevelClass D AP T₀ P₀ →
    ∃ (N : ℝ → Space d) (lN : ℝ), InLevelClass D AP lN N ∧ IsLengthParam D N lN ∧ InjOn N (Icc 0 lN) ∧
      MapsTo N (Icc 0 lN) (P₀ '' Icc 0 T₀) ∧
      ∃ φ : Space d → ℝ, (∀ r ∈ Icc 0 lN, φ (N r) = r) ∧ ∀ s ∈ Icc 0 T₀, ∀ s' ∈ Icc 0 T₀, |φ (P₀ s) - φ (P₀ s')| ≤ |s - s'|

/-- The cells, of a radius below any given bound. Only the fields `N, lN, n, rm, rp, ϱ` of the skeleton matter; the others are arbitrary. -/
def Step02 : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ (N : ℝ → Space d) (lN : ℝ), 0 < lN → ContinuousOn N (Icc 0 lN) → InjOn N (Icc 0 lN) →
    MapsTo N (Icc 0 lN) (cbox 0 6 \ obox 0 5) → ∀ n : ℕ, 2 ≤ n → ∀ ϱ₀ : ℝ, 0 < ϱ₀ →
    ∃ (ϱ : ℝ) (rm rp : ℕ → ℝ), ϱ ≤ ϱ₀ ∧ ∀ S : Skel d, S.N = N → S.lN = lN → S.n = n → S.ϱ = ϱ → S.rm = rm → S.rp = rp → IsCells S

/-- The two connectors in one cell. `J` is the arc of the mark, `r` its number `ϰ`. The proof uses Theorem B.8. -/
def Step03 : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ (z : Space d) (ϱ : ℝ), 0 < ϱ → ∀ p₁ ∈ lsph z ϱ, ∀ p₂ ∈ lsph z ϱ, p₁ ≠ p₂ →
    ∀ (J : ℝ → Space d) (a b r : ℝ), a ≤ b → ContinuousOn J (Icc a b) → InjOn J (Icc a b) → MapsTo J (Icc a b) (obox z ϱ) → 0 < r →
    Disjoint (cbox (J a) r) (cbox (J b) r) → cbox (J a) r ⊆ obox z ϱ → cbox (J b) r ⊆ obox z ϱ →
    ∃ c₁ c₂ : Conn d, IsConn c₁ (cbox z ϱ) p₁ (cbox (J a) (r / 2)) ∧ IsConn c₂ (cbox z ϱ) p₂ (cbox (J b) (r / 2)) ∧
      (∀ x ∈ c₁.all, x ∈ J '' Icc a b → x ∈ cbox (J a) (r / 2)) ∧ (∀ x ∈ c₂.all, x ∈ J '' Icc a b → x ∈ cbox (J b) (r / 2)) ∧
      Disjoint (c₁.seg (-c₁.len) (2 * c₁.len)) (J '' Icc a b) ∧ Disjoint (c₂.seg (-c₂.len) (2 * c₂.len)) (J '' Icc a b) ∧
      Disjoint c₁.all c₂.all

/-- All small tube radii are admissible. -/
def Step04 : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ (D E : ExtMetric (Space d)) (S : Skel d), IsSkel D E S → ∀ R : ℕ, ∀ᶠ h in 𝓝[>] (0 : ℝ), IsTube S R h

/-- The numbers of Step 4 (ii): `hw = 2^{5-l}`, `w = 2^{-C₂ l}`, `ε₁ = 2 C Λ² h^{-1} 2^{-(9/10) l}`. `Etot` bounds the total `E`-length of the marks which a path in the network uses. -/
def Step05 : Prop :=
  ∀ (C₂ C h A₂ Etot emin ε' : ℝ) (R L l₀ : ℕ), 0 < C₂ → C₂ + 1 ≤ 9 / 10 * R → 0 < C → 0 < h → h < 1 / 8 → 0 < A₂ → 0 ≤ Etot → 0 < emin →
    0 < ε' → 1 ≤ L → ∃ (l : ℕ) (mu : ℚ), l₀ ≤ l ∧ (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ h / 32 ∧ 0 < mu ∧ (mu : ℝ) ≤ 1 / 4 ∧
      (mu : ℝ) * Etot ≤ (2 : ℝ) ^ (-(C₂ * l)) / 32 ∧
      2 * C * L ^ 2 / h * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) < ε' ∧
      A₂ < (ε' / (2 * C * L ^ 2 / h * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l))) ^ R * (mu * emin)

/-- The number `M`. The total `E`-length of the used parts of the marks is at most `3 Σ_i e_i^*` (the text has `E_tot`; the constant `3` avoids a case distinction). -/
def Step06 : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ (D E : ExtMetric (Space d)), IsLocallyRegular D → IsLocallyRegular E → (∀ p, E p ≤ D p) →
    ∀ Fin : Space d → Prop, FinPts D E Fin → ∀ S : Skel d, IsSkel D E S → D.IsCurve S.N 0 S.lN → D.len S.N 0 S.lN < ∞ →
    ∀ (R : ℕ) (h : ℝ), IsTube S R h → ∀ Θ : Set (Space d), Θ.Finite → (∀ y ∈ Θ, Fin y) →
    ∃ M : ℝ, 0 < M ∧ ∀ (ξ : ℝ) (f : Space d → ℝ) (lam mu ρ : ℝ), 0 < lam → lam ≤ mu → IsWeight ξ f lam mu ρ (S.core h) S.marks →
      (∀ x ∈ netPts S h Θ, ∀ y ∈ netPts S h Θ, intDist (discMet ξ f E) ringR x y ≤
        ENNReal.ofReal (lam * M + mu * (3 * ∑ i ∈ Finset.Ioo 0 S.n, (E.len (S.J i) (S.a i) (S.b i)).toReal))) ∧
      ∀ i ∈ Finset.Ioo 0 S.n, ∀ x ∈ Θ, (∃ y ∈ (S.c₁ i).all, x ∈ obox y h) → ∀ x' ∈ Θ, (∃ y ∈ (S.c₂ i).all, x' ∈ obox y h) →
        intDist (discMet ξ f E) ringR x x' ≤ ENNReal.ofReal (lam * M + mu * (E.len (S.J i) (S.a i) (S.b i)).toReal)

/-- Cubical sets between a compact set and its neighborhood. -/
def Step07 : Prop :=
  ∀ {d : ℕ} (K : Set (Space d)) (ρ : ℝ), IsCompact K → 0 < ρ →
    ∃ T T' : Finset (ℤ × Zd d), K ⊆ interior (cubeUnion T) ∧ cubeUnion T ⊆ interior (cubeUnion T') ∧ cubeUnion T' ⊆ supNhd K ρ

/-- The time which `P₀` spends in `int A`. -/
def Step08 : Prop :=
  ∀ {d : ℕ} (S : Skel d), IsCells S → ∀ (T₀ : ℝ) (P₀ : ℝ → Space d), MapsTo S.N (Icc 0 S.lN) (P₀ '' Icc 0 T₀) →
    (∃ φ : Space d → ℝ, (∀ r ∈ Icc 0 S.lN, φ (S.N r) = r) ∧ ∀ s ∈ Icc 0 T₀, ∀ s' ∈ Icc 0 T₀, |φ (P₀ s) - φ (P₀ s')| ≤ |s - s'|) →
    ∀ A : Set (Space d), S.arcs ⊆ A → ENNReal.ofReal (7 / 8 * S.lN) ≤ volume {s | s ∈ Icc 0 T₀ ∧ P₀ s ∈ A}

/-- Long excursions: the consequence (act) of restoration, with `c = 1/2`, `b = b₁`. The hypotheses on `σm`, `σp` are the conclusion of Lemma 11.7 for `X = D`. -/
def Step09 : Prop :=
  ∀ {d : ℕ} (ξ : ℝ) (f : Space d → ℝ) (E : ExtMetric (Space d)) (P : ℝ → Space d) (As b₁ τm τp σm σp : ℝ), IsBump f → IsLocallyRegular E → 0 < As →
    τm ≤ τp → σm ≤ τm → τp ≤ σp → P σm ∈ cbox 0 8 \ obox 0 7 → P σp ∈ cbox 0 8 \ obox 0 7 →
    intDist E (cbox 0 8 \ obox 0 6.9) (P σm) (P σp) ≤ ENNReal.ofReal (1 / 4 * (σp - σm) + As) →
    ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc σm τm ∧ P s ∈ cbox 0 7 \ obox 0 6.5} → 4 * As < σp - σm →
    σm < σp ∧ P σm ∈ ringR ∧ P σp ∈ ringR ∧ intDist (discMet ξ f E) ringR (P σm) (P σp) ≤ ENNReal.ofReal (1 / 2 * (σp - σm)) ∧
      ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc σm σp ∧ P s ∈ ringR}

/-- Contact with the network, (11.13), at the scale `J`; `δ` is smaller than the distance of the endpoints of all arcs. -/
def Step10 : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ (D E : ExtMetric (Space d)), IsLocallyRegular D → IsLocallyRegular E → ∀ S : Skel d, IsSkel D E S →
    ∀ AP Etot A₂ C₅ : ℝ, 0 < C₅ → 0 ≤ A₂ → 0 ≤ Etot → D.IsCurve S.N 0 S.lN → D.len S.N 0 S.lN ≤ ENNReal.ofReal AP → 0 ≤ AP →
    (∀ i ∈ Finset.Ioo 0 S.n, E.len (S.J i) (S.a i) (S.b i) ≤ ENNReal.ofReal Etot) →
    ∀ (R : ℕ) (h : ℝ), IsTube S R h → ∀ (J : ℕ) (Θ : Set (Space d)), 1 ≤ J → ContactC C₅ J D E Θ → ContactD C₅ J D E → (2 : ℝ) ^ (5 - (J : ℝ)) ≤ h →
    (∀ k < S.n, S.N (S.rm (k + 1)) ∉ obox (S.N (S.rp k)) ((2 : ℝ) ^ (5 - (J : ℝ)))) →
    (∀ i ∈ Finset.Ioo 0 S.n, S.J i (S.b i) ∉ obox (S.J i (S.a i)) ((2 : ℝ) ^ (5 - (J : ℝ)))) →
    ∀ x₀ ∈ S.core h ∪ S.marks, ∀ (Q : ℝ → Space d) (a b : ℝ), D.IsCurve Q a b → D.len Q a b ≤ ENNReal.ofReal A₂ →
      MapsTo Q (Icc a b) (cbox x₀ ((2 : ℝ) ^ (4 - (J : ℝ)))) → (∃ s ∈ Icc a b, Q s ∈ cbox x₀ ((2 : ℝ) ^ (-(2 * (J : ℝ))))) →
      (∃ s ∈ Icc a b, Q s ∈ lsph x₀ ((2 : ℝ) ^ (4 - (J : ℝ)))) →
      ∃ s ∈ Icc a b, ∃ ν ∈ netPts S h Θ, intDist E ringR (Q s) ν ≤ ENNReal.ofReal (C₅ / J * (A₂ + AP + Etot))

/-- Case 1: the path leaves the wall `𝖹 = Z₀^{(hw)}` between `tm` and `tp`. `Z₀ = 𝖹_0`, `Net` is the set of network points, `ϱ₂ = 2^{4-J₂}`, `ρ₂ = 2^{-2J₂}`. -/
def Step11 : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ (ξ : ℝ) (f : Space d → ℝ) (D E : ExtMetric (Space d)), 0 < ξ → IsLocallyRegular D → IsLocallyRegular E → IsBump f →
    ∀ (Z₀ Net : Set (Space d)) (hw ϱ₂ ρ₂ ρ w A₂ : ℝ), IsCompact Z₀ → Z₀ ⊆ cbox 0 6.5 \ obox 0 4.5 → 0 < ϱ₂ → 4 * ϱ₂ ≤ hw → hw ≤ 1 / 8 → 0 ≤ ρ →
    ρ ≤ ρ₂ → ρ₂ < ϱ₂ → 0 < w → tsupport f ⊆ supNhd Z₀ ρ →
    (∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x (hw / 2) → ENNReal.ofReal w ≤ D (x, y)) →
    (∀ x₀ ∈ Z₀, ∀ (Q : ℝ → Space d) (a b : ℝ), D.IsCurve Q a b → D.len Q a b ≤ ENNReal.ofReal A₂ → MapsTo Q (Icc a b) (cbox x₀ ϱ₂) →
      (∃ s ∈ Icc a b, Q s ∈ cbox x₀ ρ₂) → (∃ s ∈ Icc a b, Q s ∈ lsph x₀ ϱ₂) →
      ∃ s ∈ Icc a b, ∃ ν ∈ Net, intDist E ringR (Q s) ν ≤ ENNReal.ofReal (w / 16)) →
    (∀ ν ∈ Net, ∀ ν' ∈ Net, intDist (discMet ξ f E) ringR ν ν' ≤ ENNReal.ofReal (w / 8)) →
    ∀ (P : ℝ → Space d) (T tm tp t : ℝ), IsAdmissible ξ f D P T → 0 ≤ tm → tp ≤ T → tp - tm ≤ A₂ → P tm ∈ tsupport f → P tp ∈ tsupport f →
      t ∈ Icc tm tp → P t ∉ supNhd Z₀ hw →
      ∃ s₁ s₂ : ℝ, tm ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ tp ∧ P s₁ ∈ ringR ∧ P s₂ ∈ ringR ∧
        intDist (discMet ξ f E) ringR (P s₁) (P s₂) ≤ ENNReal.ofReal (1 / 4 * (s₂ - s₁)) ∧
        ENNReal.ofReal w ≤ volume {s | s ∈ Icc s₁ s₂ ∧ P s ∈ ringR}

/-- The chain of slabs on one side of a mark. `y l` is a point near the center of the slab `l`, at `ζ = (5+l) h`. -/
def Step12 : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ (ξ : ℝ) (f : Space d → ℝ) (D E : ExtMetric (Space d)), IsLocallyRegular D → IsLocallyRegular E →
    ∀ (c : Conn d) (A J O K₀ J₀ Θ : Set (Space d)) (R : ℕ) (h hw ρ ρ₁ lam mu a₀ ε₁ ε' B A₂ : ℝ) (y : ℕ → Space d),
    c.sg = 1 ∨ c.sg = -1 → 0 < c.len → IsCompact A → IsCompact J → IsCompact O → IsCompact c.inner → 0 < h → h < 1 / 8 → SideGeom h R c A J O →
    IsWeight ξ f lam mu ρ K₀ J₀ → (∀ q ∈ K₀ ∪ J₀, q ∈ supNhd (A ∪ c.mid ∪ c.inner) h ∨ q ∈ J ∨ q ∈ supNhd O h) → supNhd c.mid h ⊆ K₀ →
    c.mid ⊆ cbox 0 6.5 \ obox 0 4.5 → 0 < hw → hw ≤ h / 2 → 0 < ρ → ρ < ρ₁ → ρ ≤ h / 2 → SlabContact ξ f D E lam h hw ρ₁ a₀ ε₁ Θ →
    (∀ l < R, y l ∈ Θ ∧ y l ∈ cbox (c.pt ((5 + l) * h)) (h / 2)) → 0 < B → 0 ≤ a₀ → 0 < ε₁ → 0 < ε' → A₂ < (ε' / ε₁) ^ R * B →
    Approach ξ f D E (supNhd (K₀ ∪ J₀) hw) (supNhd A (2 * h)) (supNhd J (2 * h)) y R B A₂ a₀ ε'

/-- Case 2, for one orientation of the path: `P` passes from `L` to `Rr` through the mark. `Lp`, `Rp` are `𝖫_i^+`, `𝖱_i^+`, `Jw = (J_i^*)^{(2h)}`; `B = μ e_i^*`. -/
def Step13 : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ (ξ : ℝ) (f : Space d → ℝ) (D E : ExtMetric (Space d)), 0 < ξ → IsLocallyRegular D → IsLocallyRegular E → IsBump f →
    ∀ (Z L Rr Lp Rp Jw B₁ B₂ F : Set (Space d)) (y₁ y₂ : ℕ → Space d) (R : ℕ) (mu e cm A₂ a₀ : ℝ), 0 < mu → 0 < e → cm ∈ Ioo (0 : ℝ) 1 → 0 ≤ a₀ →
    IsClosed Lp → IsClosed Rp → IsClosed Jw → Disjoint Lp Rp → L ⊆ Lp → Rr ⊆ Rp → Z ⊆ Lp ∪ Rp ∪ Jw → Jw ∩ Lp ⊆ B₁ → Jw ∩ Rp ⊆ B₂ → Jw ⊆ F →
    (∀ x ∈ Z, x ∉ Lp → x ∉ Rp → mu ≤ Real.exp (-ξ * f x)) → ENNReal.ofReal ((1 + 2 * cm) * e) ≤ intSetDist D F B₁ B₂ →
    Approach ξ f D E Z L Jw y₁ R (mu * e) A₂ a₀ (cm / 32) → Approach ξ f D E Z Rr Jw y₂ R (mu * e) A₂ a₀ (cm / 32) →
    (∀ l < R, ∀ l' < R, intDist (discMet ξ f E) ringR (y₁ l) (y₂ l') ≤ ENNReal.ofReal (a₀ + mu * e)) → 3 * a₀ ≤ cm * (mu * e) →
    ∀ (P : ℝ → Space d) (α β : ℝ), UnitPath ξ f D P α β → MapsTo P (Icc α β) Z → P α ∈ L → P β ∈ Rr → β - α ≤ A₂ →
      ∃ s₁ s₂ : ℝ, α ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ β ∧ mu * e ≤ s₂ - s₁ ∧
        intDist (discMet ξ f E) ringR (P s₁) (P s₂) ≤ ENNReal.ofReal (((1 + cm) / (1 + 2 * cm) + cm / 16) * (s₂ - s₁))

/-- Two points near the network are on different sides of a cell, or they are near two points of `N` with parameters at distance at most `2η`. -/
def Step14 : Prop :=
  ∀ {d : ℕ} (D E : ExtMetric (Space d)) (S : Skel d), IsSkel D E S → ∀ (R : ℕ) (h ρ η : ℝ), IsTube S R h → 0 ≤ ρ → ρ ≤ h → S.lN / S.n ≤ η →
    ∀ x ∈ supNhd (S.core h ∪ S.marks) ρ, ∀ x' ∈ supNhd (S.core h ∪ S.marks) ρ,
      (∃ i ∈ Finset.Ioo 0 S.n, x ∈ supNhd (S.left i) (2 * h) ∧ x' ∈ supNhd (S.right i) (2 * h) ∨
        x' ∈ supNhd (S.left i) (2 * h) ∧ x ∈ supNhd (S.right i) (2 * h)) ∨
      ∃ r ∈ Icc 0 S.lN, ∃ r' ∈ Icc 0 S.lN, |r - r'| ≤ 2 * η ∧ x ∈ cbox (S.N r) (2 * S.ϱ + ρ) ∧ x' ∈ cbox (S.N r') (2 * S.ϱ + ρ)

/-- Case 3: the bypass along `N`. -/
def Step15 : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ (ξ : ℝ) (f : Space d → ℝ) (D E : ExtMetric (Space d)), 0 < ξ → IsLocallyRegular D → IsLocallyRegular E → (∀ p, E p ≤ D p) → IsBump f →
    ∀ (N : ℝ → Space d) (lN AP A₂ η C₅ : ℝ) (J : ℕ), InLevelClass D AP lN N → IsLengthParam D N lN → 0 < C₅ → 1 ≤ J → 0 ≤ A₂ → 0 < η → (2 : ℝ) ^ (4 - (J : ℝ)) ≤ 1 / 8 →
    ContactD C₅ J D E → C₅ / J * (A₂ + AP) ≤ η → (∀ r ∈ Icc 0 lN, ∀ r' ∈ Icc 0 lN, N r' ∈ cbox (N r) ((2 : ℝ) ^ (4 - (J : ℝ))) → |r - r'| ≤ η) →
    ∀ (P : ℝ → Space d) (T σm σp tm tp r r' : ℝ), IsAdmissible ξ f D P T → 0 ≤ σm → σm ≤ tm → tm ≤ tp → tp ≤ σp → σp ≤ T → σp - σm ≤ A₂ →
      P σm ∉ obox 0 7 → P σp ∉ obox 0 7 → (∀ s ∈ Ico σm tm, f (P s) = 0) → (∀ s ∈ Ioc tp σp, f (P s) = 0) → r ∈ Icc 0 lN → r' ∈ Icc 0 lN → |r - r'| ≤ 2 * η →
      P tm ∈ cbox (N r) ((2 : ℝ) ^ (-(2 * (J : ℝ)))) → P tp ∈ cbox (N r') ((2 : ℝ) ^ (-(2 * (J : ℝ)))) →
      ∃ s₁ s₂ : ℝ, σm ≤ s₁ ∧ s₁ ≤ tm ∧ tp ≤ s₂ ∧ s₂ ≤ σp ∧ P s₁ ∈ ringR ∧ P s₂ ∈ ringR ∧ intDist E ringR (P s₁) (P s₂) ≤ ENNReal.ofReal (6 * η)

end NonposCharge.Proofs.Bind
