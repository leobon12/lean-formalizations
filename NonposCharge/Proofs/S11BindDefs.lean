import NonposCharge.Defs.S11Con

/-!
# `prop:binding`, first part: the inputs, the skeleton, the tubes

The proof of Proposition 11.13 is cut into the propositions `Step01` ... `Step15` (`S11BindDefs`, `S11BindSteps`). Where the text uses Lemma 11.7, 11.8 or 11.10, the step has the
consequence which it uses as an explicit hypothesis, and the assembly `binding_of_steps` (`S11BindAsm`) derives this hypothesis from the lemma.

Difference from the text: in Steps 8 and 9 the sets `⋃_{a ≤ i-2} K_a ∪ K_i^{1'} ∪ ⋃_{k<i} J_k^*` are replaced by the larger compact sets `Skel.left i`, which contain the whole cells `k < i` and the arc `N([0,r_i^-])`; the same for
`Skel.right i`. So the sets `K_a` do not occur.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

/-! ### The four lemmas used, and the proposition -/


/-- the statement of Lemma 11.7, `restoration` -/
def InRestoration : Prop := ∀ {d : ℕ} (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ),
    ∀ L : ℕ, ∃ As b₁ : ℝ, 1 ≤ As ∧ b₁ ∈ Ioo (0 : ℝ) 1 ∧ ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) →
      IsLocallyRegular D → IsLocallyRegular E → Certified ξ q L ⊤ η D E → ∀ X : ExtMetric (Space d), X = D ∨ X = E →
      ∀ (f : Space d → ℝ) (P : ℝ → Space d) (T : ℝ), IsBump f → IsAdmissible ξ f X P T →
      ∀ τm τp : ℝ, IsLeast {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τm → IsGreatest {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τp →
      ∃ σm ∈ Icc 0 τm, ∃ σp ∈ Icc τp T, P σm ∈ cbox 0 8 \ obox 0 7 ∧ P σp ∈ cbox 0 8 \ obox 0 7 ∧
        intDist E (cbox 0 8 \ obox 0 6.9) (P σm) (P σp) ≤ ENNReal.ofReal (1 / 4 * (σp - σm) + As) ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc σm τm ∧ P s ∈ cbox 0 7 \ obox 0 6.5} ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc τp σp ∧ P s ∈ cbox 0 7 \ obox 0 6.5}

/-- the statement of Lemma 11.8, `contact_solid_slab` -/
def InSlab : Prop := ∀ {d : ℕ} (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular D →
      IsLocallyRegular E → Certified ξ q L ⊤ η D E → (∀ p, E p ≤ D p) →
      ∀ (v : Space d) (h : ℝ), h ∈ Ioo (0 : ℝ) (1 / 8) → cbox v (4 * h) ⊆ ringR → ∀ (i₀ : Fin d) (l j : ℕ), L ≤ l → l < j →
      (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ h / 32 →
      let slab : Set (Space d) := {x | |x i₀ - v i₀| ≤ h / 2 ∧ ∀ i, i ≠ i₀ → |x i - v i| ≤ h + (2 : ℝ) ^ (5 - (l : ℝ))}
      ∀ (lam : ℝ) (f : Space d → ℝ), lam ∈ Ioo (0 : ℝ) 1 → IsBump f → (∀ x, lam ≤ Real.exp (-ξ * f x)) →
      (∀ x ∈ cbox v h, Real.exp (-ξ * f x) = lam) → (∀ x ∈ slab, (∃ i, i ≠ i₀ ∧ h + (2 : ℝ) ^ (-(j : ℝ)) ≤ |x i - v i|) → f x = 0) →
      ∀ (P : ℝ → Space d) (s s' : ℝ), D.IsCurve P s s' → MapsTo P (Icc s s') slab →
      (∀ r r' : ℝ, s ≤ r → r ≤ r' → r' ≤ s' → (discMet ξ f D).len P r r' = ENNReal.ofReal (r' - r)) →
      (P s i₀ = v i₀ - h / 2 ∧ P s' i₀ = v i₀ + h / 2 ∨ P s i₀ = v i₀ + h / 2 ∧ P s' i₀ = v i₀ - h / 2) →
      ∀ y ∈ cbox v (h / 2), ∃ σ ∈ Icc s s', intDist (discMet ξ f E) (cbox v (2 * h)) (P σ) y ≤
        ENNReal.ofReal lam * (ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + 2 * L * gFun ξ q η ⊤ l y) +
          ENNReal.ofReal (C * L ^ 2 / h * ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l) + lam⁻¹ * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j)) * (s' - s))

/-- the statement of Lemma 11.10, `finite_points` -/
def InFinite : Prop := ∀ {d : ℕ} (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ),
    ∀ L₅ : ℕ, ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ (C₇ : ℝ) (κ : ℕ → PosReal) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) (J₅ L : ℕ), 1 ≤ C₇ →
      IsRegularTriple ξ q C₇ κ η D E L₅ J₅ → Certified ξ q L ⊤ η D E → ∀ X : ExtMetric (Space d), X = D ∨ X = E →
      (∀ (Q : ℝ → Space d) (a b : ℝ), X.IsCurve Q a b → X.len Q a b < ∞ → MapsTo Q (Icc a b) annA → (∃ s ∈ Icc a b, Q s ≠ Q a) →
        ∃ s ∈ Icc a b, IsFinitePt ξ q η (Q s)) ∧
      (∀ Y : Set (Space d), IsOpen Y → IsConnected Y → Y ⊆ interior annA →
        (∀ y ∈ Y, ∀ y' ∈ Y, IsFinitePt ξ q η y → IsFinitePt ξ q η y' → intDist E Y y y' < ∞) ∧
        ∀ U : Set (Space d), IsOpen U → U.Nonempty → U ⊆ Y → ∃ y ∈ U, IsFinitePt ξ q η y) ∧
      (∀ J : ℕ, ∃ Θ : Set (Space d), Θ.Finite ∧ (∀ y ∈ Θ, IsFinitePt ξ q η y) ∧ (J₅ ≤ J →
        ∀ (y₀ : Space d) (h : ℝ), cbox y₀ h ⊆ cbox 0 11 → (2 : ℝ) ^ (5 - (J : ℝ)) ≤ h → ∀ x ∈ cbox y₀ h, ∀ (Q : ℝ → Space d) (a b : ℝ),
          X.IsCurve Q a b → X.len Q a b < ∞ → MapsTo Q (Icc a b) (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
          (∃ s ∈ Icc a b, Q s ∈ cbox x ((2 : ℝ) ^ (-(2 * (J : ℝ))))) → (∃ s ∈ Icc a b, Q s ∈ lsph x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
          ∃ s ∈ Icc a b, ∃ y' ∈ Θ ∩ obox y₀ h,
            intDist E (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) (Q s) y' ≤ ENNReal.ofReal (C₅ / J) * X.len Q a b)) ∧
      ∀ J : ℕ, J₅ ≤ J → ∀ x ∈ cbox (0 : Space d) 11, ∀ X' : ExtMetric (Space d), X' = D ∨ X' = E →
        ∀ (Q Q' : ℝ → Space d) (a b a' b' : ℝ), X.IsCurve Q a b → X'.IsCurve Q' a' b' → X.len Q a b < ∞ → X'.len Q' a' b' < ∞ →
          MapsTo Q (Icc a b) (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) → MapsTo Q' (Icc a' b') (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
          (∃ s ∈ Icc a b, Q s ∈ cbox x ((2 : ℝ) ^ (-(2 * (J : ℝ))))) → (∃ s ∈ Icc a b, Q s ∈ lsph x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
          (∃ s ∈ Icc a' b', Q' s ∈ cbox x ((2 : ℝ) ^ (-(2 * (J : ℝ))))) → (∃ s ∈ Icc a' b', Q' s ∈ lsph x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
          ∃ s ∈ Icc a b, ∃ s' ∈ Icc a' b', intDist E (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) (Q s) (Q' s') ≤
            ENNReal.ofReal (C₅ / J) * (X.len Q a b + X'.len Q' a' b')

/-- the statement of Lemma 11.5, `mark_shape` -/
def InMark : Prop := ∀ {d : ℕ} (hd : 3 ≤ d) (D E : ExtMetric (Space d)) (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) (U : Set (Space d))
    (hU : IsOpen U) (hJ : HasMark D E U),
    ∃ (Js : ℝ → Space d) (a b : ℝ) (F : Polycube d) (r cm : ℝ), E.IsCurve Js a b ∧ InjOn Js (Icc a b) ∧ MapsTo Js (Icc a b) U ∧ Js a ≠ Js b ∧
      (F : Set (Space d)) ⊆ U ∧ MapsTo Js (Icc a b) (interior (F : Set (Space d))) ∧ 0 < r ∧ cm ∈ Ioo (0 : ℝ) 1 ∧
      Disjoint (cbox (Js a) r) (cbox (Js b) r) ∧ cbox (Js a) r ⊆ interior (F : Set (Space d)) ∧ cbox (Js b) r ⊆ interior (F : Set (Space d)) ∧
      0 < E.len Js a b ∧ E.len Js a b < ∞ ∧
      ENNReal.ofReal (1 + 2 * cm) * E.len Js a b ≤ intSetDist D F (cbox (Js a) r) (cbox (Js b) r)

/-- the statement of Proposition 11.13, `exists_binding_profile` -/
def Target : Prop := ∀ {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {b₀ : ℕ} (hb₀ : IsBaseShift K b₀) {v : ℕ → TestNoise d}
    (hv : IsProfileList K ξ b₀ v) {C₇ : ℝ} (hC₇ : 1 ≤ C₇) (κ : ℕ → PosReal) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) {L₅ J₅ L : ℕ}
    (hreg : IsRegularTriple ξ (charge K ξ) C₇ κ η D E L₅ J₅) (hcert : Certified ξ (charge K ξ) L ⊤ η D E) {AP ε₀ ell0 : ℝ} (hAP : 1 ≤ AP)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) (hell : IsCrossConst d ξ (charge K ξ) L ell0) {T₀ : ℝ} {P₀ : ℝ → Space d} (hP : InLevelClass D AP T₀ P₀),
    ∃ (i : ℕ) (c b : ℝ), c ∈ Ioo (0 : ℝ) 1 ∧ 0 < b ∧ IsBinding ξ ((v i).T K) c b (1 / 2 * ε₀) D E ∧
      ∃ (A Ap V Vp : Set (Space d)) (lam mu : ℚ), IsProfileData A Ap V Vp lam mu ∧ IsProfile K ξ b₀ A Ap V Vp lam mu (v i) ∧
        ENNReal.ofReal (7 / 8 * ell0) ≤ volume {s | s ∈ Icc 0 T₀ ∧ P₀ s ∈ interior A} ∧ (lam : ℝ) ≤ 1 / 4

/-! ### Connectors -/

/-- A connector: three consecutive segments of length `len` on one line parallel to the axis `i₀`, and the rest `rest` of the connector, with the small cube at its end. `v` is the first endpoint of the middle segment `m`. -/
structure Conn (d : ℕ) where
  v : Space d
  i₀ : Fin d
  sg : ℝ
  len : ℝ
  rest : Set (Space d)

namespace Conn

/-- the coordinate `ζ` in the direction of the line -/
def zeta (c : Conn d) (x : Space d) : ℝ := c.sg * (x c.i₀ - c.v c.i₀)
/-- the points of the line with `ζ ∈ [α,β]` -/
def seg (c : Conn d) (α β : ℝ) : Set (Space d) := {x | (∀ i, i ≠ c.i₀ → x i = c.v i) ∧ c.zeta x ∈ Icc α β}
/-- the first third -/
def outer (c : Conn d) : Set (Space d) := c.seg (-c.len) 0
/-- the middle third `m` -/
def mid (c : Conn d) : Set (Space d) := c.seg 0 c.len
/-- the last third and the rest, `K''` -/
def inner (c : Conn d) : Set (Space d) := c.seg c.len (2 * c.len) ∪ c.rest
/-- the whole connector -/
def all (c : Conn d) : Set (Space d) := c.seg (-c.len) (2 * c.len) ∪ c.rest
/-- the point of the line with coordinate `t` -/
def pt (c : Conn d) (t : ℝ) : Space d := c.v + EuclideanSpace.single c.i₀ (c.sg * t)

end Conn

/-- `c` is a connector in `Q` which starts at `p` and ends with the set `B`. -/
structure IsConn (c : Conn d) (Q : Set (Space d)) (p : Space d) (B : Set (Space d)) : Prop where
  sg : c.sg = 1 ∨ c.sg = -1
  len_pos : 0 < c.len
  start : p ∈ c.seg (-c.len) (-c.len)
  compact : IsCompact c.rest
  sep : ∀ x ∈ c.rest, x ∈ c.seg (-c.len) (2 * c.len) → 2 * c.len ≤ c.zeta x
  conn : IsConnected c.all
  sub : c.all ⊆ Q
  box : B ⊆ c.rest

/-! ### The skeleton: the arc, the cells, the marks and the connectors (Steps 1 to 3) -/

/-- The data of Steps 1 to 3. The indices of the cells are `0 < i < n`. `J i : [a i, b i] → ℝ^d` is the arc of the mark `i`, `κ i = ϰ_i`; `rm i = r_i^-`, `rp i = r_i^+`. -/
structure Skel (d : ℕ) where
  N : ℝ → Space d
  lN : ℝ
  n : ℕ
  rm : ℕ → ℝ
  rp : ℕ → ℝ
  ϱ : ℝ
  J : ℕ → ℝ → Space d
  a : ℕ → ℝ
  b : ℕ → ℝ
  F : ℕ → Polycube d
  κ : ℕ → ℝ
  cm : ℕ → ℝ
  c₁ : ℕ → Conn d
  c₂ : ℕ → Conn d

namespace Skel

/-- `r_i` -/
def r (S : Skel d) (i : ℕ) : ℝ := i * (S.lN / S.n)
/-- `C_i` -/
def cell (S : Skel d) (i : ℕ) : Set (Space d) := cbox (S.N (S.r i)) S.ϱ
/-- `N_a` -/
def arc (S : Skel d) (k : ℕ) : Set (Space d) := S.N '' Icc (S.rp k) (S.rm (k + 1))
/-- the arc `J_i^*` -/
def mark (S : Skel d) (i : ℕ) : Set (Space d) := S.J i '' Icc (S.a i) (S.b i)
/-- the part before the cell `i` -/
def left (S : Skel d) (i : ℕ) : Set (Space d) :=
  S.N '' Icc 0 (S.rm i) ∪ (⋃ k ∈ Finset.Ioo 0 i, S.cell k) ∪ (S.c₁ i).outer
/-- the part after the cell `i` -/
def right (S : Skel d) (i : ℕ) : Set (Space d) :=
  S.N '' Icc (S.rp i) S.lN ∪ (⋃ k ∈ Finset.Ioo i S.n, S.cell k) ∪ (S.c₂ i).outer
/-- `L_i^+` before the thickening -/
def leftP (S : Skel d) (i : ℕ) : Set (Space d) := S.left i ∪ (S.c₁ i).mid ∪ (S.c₁ i).inner
/-- `R_i^+` before the thickening -/
def rightP (S : Skel d) (i : ℕ) : Set (Space d) := S.right i ∪ (S.c₂ i).mid ∪ (S.c₂ i).inner
/-- `⋃_a N_a` -/
def arcs (S : Skel d) : Set (Space d) := ⋃ k ∈ Finset.range S.n, S.arc k
/-- `⋃_a 𝖪_a`, for the tube radius `h` -/
def core (S : Skel d) (h : ℝ) : Set (Space d) :=
  S.arcs ∪ ⋃ i ∈ Finset.Ioo 0 S.n, (supNhd (S.c₁ i).all h ∪ supNhd (S.c₂ i).all h)
/-- `⋃_i J_i^*` -/
def marks (S : Skel d) : Set (Space d) := ⋃ i ∈ Finset.Ioo 0 S.n, S.mark i

end Skel

/-- The properties of the cells (Step 2). -/
structure IsCells (S : Skel d) : Prop where
  cont : ContinuousOn S.N (Icc 0 S.lN)
  inj : InjOn S.N (Icc 0 S.lN)
  maps : MapsTo S.N (Icc 0 S.lN) (cbox 0 6 \ obox 0 5)
  lN_pos : 0 < S.lN
  two_le : 2 ≤ S.n
  rho_pos : 0 < S.ϱ
  rho_le : S.ϱ ≤ 1 / 16
  rp_zero : S.rp 0 = 0
  rm_last : S.rm S.n = S.lN
  rm_lt : ∀ i ∈ Finset.Ioo 0 S.n, S.rm i < S.r i
  lt_rp : ∀ i ∈ Finset.Ioo 0 S.n, S.r i < S.rp i
  width : ∀ i ∈ Finset.Ioo 0 S.n, S.rp i - S.rm i ≤ S.lN / (8 * S.n)
  rm_bd : ∀ i ∈ Finset.Ioo 0 S.n, S.N (S.rm i) ∈ lsph (S.N (S.r i)) S.ϱ
  rp_bd : ∀ i ∈ Finset.Ioo 0 S.n, S.N (S.rp i) ∈ lsph (S.N (S.r i)) S.ϱ
  time : ∀ i ∈ Finset.Ioo 0 S.n, ∀ s ∈ Icc 0 S.lN, S.N s ∈ S.cell i → s ∈ Icc (S.rm i) (S.rp i)
  disj : ∀ i ∈ Finset.Ioo 0 S.n, ∀ k ∈ Finset.Ioo 0 S.n, i ≠ k → Disjoint (S.cell i) (S.cell k)

/-- The properties of the marks and the connectors in the cell `i` (Step 3). -/
structure IsCellFill (D E : ExtMetric (Space d)) (S : Skel d) (i : ℕ) : Prop where
  curve : E.IsCurve (S.J i) (S.a i) (S.b i)
  cont : ContinuousOn (S.J i) (Icc (S.a i) (S.b i))
  ne : S.J i (S.a i) ≠ S.J i (S.b i)
  maps : S.mark i ⊆ obox (S.N (S.r i)) S.ϱ
  len_pos : 0 < E.len (S.J i) (S.a i) (S.b i)
  len_fin : E.len (S.J i) (S.a i) (S.b i) < ∞
  kappa : 0 < S.κ i
  cm_mem : S.cm i ∈ Ioo (0 : ℝ) 1
  inF : S.mark i ⊆ interior (S.F i : Set (Space d))
  gap : ENNReal.ofReal (1 + 2 * S.cm i) * E.len (S.J i) (S.a i) (S.b i) ≤
    intSetDist D (S.F i) (cbox (S.J i (S.a i)) (S.κ i)) (cbox (S.J i (S.b i)) (S.κ i))
  conn₁ : IsConn (S.c₁ i) (S.cell i) (S.N (S.rm i)) (cbox (S.J i (S.a i)) (S.κ i / 2))
  conn₂ : IsConn (S.c₂ i) (S.cell i) (S.N (S.rp i)) (cbox (S.J i (S.b i)) (S.κ i / 2))
  mark₁ : ∀ x ∈ (S.c₁ i).all, x ∈ S.mark i → x ∈ cbox (S.J i (S.a i)) (S.κ i / 2)
  mark₂ : ∀ x ∈ (S.c₂ i).all, x ∈ S.mark i → x ∈ cbox (S.J i (S.b i)) (S.κ i / 2)
  line₁ : Disjoint ((S.c₁ i).seg (-(S.c₁ i).len) (2 * (S.c₁ i).len)) (S.mark i)
  line₂ : Disjoint ((S.c₂ i).seg (-(S.c₂ i).len) (2 * (S.c₂ i).len)) (S.mark i)
  disj : Disjoint (S.c₁ i).all (S.c₂ i).all

/-- The skeleton of Steps 1 to 3. -/
structure IsSkel (D E : ExtMetric (Space d)) (S : Skel d) : Prop where
  cells : IsCells S
  fill : ∀ i ∈ Finset.Ioo 0 S.n, IsCellFill D E S i

/-! ### The tubes (Step 4 (i)) -/

/-- The position of one connector `c` at the tube radius `h`: `A` is the part of the network before `c`, `J` the mark, `O` the part of the network on the other side of the mark. -/
structure SideGeom (h : ℝ) (R : ℕ) (c : Conn d) (A J O : Set (Space d)) : Prop where
  long : (R + 12) * h ≤ c.len
  AK : Disjoint (supNhd A (2 * h)) (supNhd c.inner (2 * h))
  AJ : Disjoint (supNhd A (2 * h)) (supNhd J (2 * h))
  mJ : ∀ p ∈ c.mid, ∀ q ∈ J, q ∉ cbox p (4 * h)
  mA : ∀ p ∈ c.mid, ∀ q ∈ A, q ∈ obox p (4 * h) → c.zeta p < 4 * h
  mK : ∀ p ∈ c.mid, ∀ q ∈ c.inner, q ∈ obox p (4 * h) → c.len - 4 * h < c.zeta p
  other : Disjoint (supNhd (A ∪ c.mid ∪ c.inner) (2 * h)) (supNhd O (2 * h))

/-- The conditions on the tube radius in Step 4 (i). -/
structure IsTube (S : Skel d) (R : ℕ) (h : ℝ) : Prop where
  pos : 0 < h
  lt : h < 1 / 8
  le : h ≤ S.ϱ
  side₁ : ∀ i ∈ Finset.Ioo 0 S.n, SideGeom h R (S.c₁ i) (S.left i) (S.mark i) (S.rightP i)
  side₂ : ∀ i ∈ Finset.Ioo 0 S.n, SideGeom h R (S.c₂ i) (S.right i) (S.mark i) (S.leftP i)
  mark₁ : ∀ i ∈ Finset.Ioo 0 S.n, supNhd (S.mark i) (2 * h) ∩ supNhd (S.leftP i) (2 * h) ⊆ cbox (S.J i (S.a i)) (S.κ i)
  mark₂ : ∀ i ∈ Finset.Ioo 0 S.n, supNhd (S.mark i) (2 * h) ∩ supNhd (S.rightP i) (2 * h) ⊆ cbox (S.J i (S.b i)) (S.κ i)
  inF : ∀ i ∈ Finset.Ioo 0 S.n, supNhd (S.mark i) (2 * h) ⊆ (S.F i : Set (Space d))

/-! ### Weights and paths -/

/-- The properties of the profile `f` with `θ = e^{-ξf}` which are used after Step 4: `K₀ = ⋃_a 𝖪_a`, `J₀ = ⋃_i J_i^*`, `ρ = ρ'`. -/
structure IsWeight (ξ : ℝ) (f : Space d → ℝ) (lam mu ρ : ℝ) (K₀ J₀ : Set (Space d)) : Prop where
  bump : IsBump f
  lower : ∀ x, lam ≤ Real.exp (-ξ * f x)
  on_core : ∀ x ∈ K₀, Real.exp (-ξ * f x) = lam
  on_mark : ∀ x ∈ J₀, Real.exp (-ξ * f x) ≤ mu
  off_core : ∀ x ∉ supNhd K₀ ρ, mu ≤ Real.exp (-ξ * f x)
  supp : tsupport f ⊆ supNhd (K₀ ∪ J₀) ρ

/-- `P` is a `D`-path on `[α,β]` and the parameter is the length for `D_f`. -/
structure UnitPath (ξ : ℝ) (f : Space d → ℝ) (D : ExtMetric (Space d)) (P : ℝ → Space d) (α β : ℝ) : Prop where
  curve : D.IsCurve P α β
  unit : ∀ r r' : ℝ, α ≤ r → r ≤ r' → r' ≤ β → (discMet ξ f D).len P r r' = ENNReal.ofReal (r' - r)

/-- The network points of Step 4 (iv): the points of the arcs `N_a` and `J_i^*`, and the points of the finite set `Θ` in the open tubes. -/
def netPts (S : Skel d) (h : ℝ) (Θ : Set (Space d)) : Set (Space d) :=
  S.arcs ∪ S.marks ∪ {x | x ∈ Θ ∧ ∃ i ∈ Finset.Ioo 0 S.n, (∃ y ∈ (S.c₁ i).all, x ∈ obox y h) ∨ ∃ y ∈ (S.c₂ i).all, x ∈ obox y h}

/-- What Step 4 (iv) uses about finite points (Lemma 11.10 (a), (b)). -/
structure FinPts (D E : ExtMetric (Space d)) (Fin : Space d → Prop) : Prop where
  path : ∀ X : ExtMetric (Space d), X = D ∨ X = E → ∀ (Q : ℝ → Space d) (a b : ℝ), X.IsCurve Q a b → X.len Q a b < ∞ →
    MapsTo Q (Icc a b) annA → (∃ s ∈ Icc a b, Q s ≠ Q a) → ∃ s ∈ Icc a b, Fin (Q s)
  join : ∀ Y : Set (Space d), IsOpen Y → IsConnected Y → Y ⊆ interior annA → ∀ y ∈ Y, ∀ y' ∈ Y, Fin y → Fin y' →
    intDist E Y y y' < ∞
  dense : ∀ Y : Set (Space d), IsOpen Y → IsConnected Y → Y ⊆ interior annA → ∃ y ∈ Y, Fin y

/-- Lemma 11.10 (c) for `X = D`, one `J` and the set `Θ`. -/
def ContactC (C₅ : ℝ) (J : ℕ) (D E : ExtMetric (Space d)) (Θ : Set (Space d)) : Prop :=
  ∀ (y₀ : Space d) (h : ℝ), cbox y₀ h ⊆ cbox 0 11 → (2 : ℝ) ^ (5 - (J : ℝ)) ≤ h → ∀ x ∈ cbox y₀ h, ∀ (Q : ℝ → Space d) (a b : ℝ),
    D.IsCurve Q a b → D.len Q a b < ∞ → MapsTo Q (Icc a b) (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
    (∃ s ∈ Icc a b, Q s ∈ cbox x ((2 : ℝ) ^ (-(2 * (J : ℝ))))) → (∃ s ∈ Icc a b, Q s ∈ lsph x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
    ∃ s ∈ Icc a b, ∃ y' ∈ Θ ∩ obox y₀ h, intDist E (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) (Q s) y' ≤ ENNReal.ofReal (C₅ / J) * D.len Q a b

/-- Lemma 11.10 (d) for `X = D` and one `J`. -/
def ContactD (C₅ : ℝ) (J : ℕ) (D E : ExtMetric (Space d)) : Prop :=
  ∀ x ∈ cbox (0 : Space d) 11, ∀ X' : ExtMetric (Space d), X' = D ∨ X' = E →
    ∀ (Q Q' : ℝ → Space d) (a b a' b' : ℝ), D.IsCurve Q a b → X'.IsCurve Q' a' b' → D.len Q a b < ∞ → X'.len Q' a' b' < ∞ →
      MapsTo Q (Icc a b) (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) → MapsTo Q' (Icc a' b') (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
      (∃ s ∈ Icc a b, Q s ∈ cbox x ((2 : ℝ) ^ (-(2 * (J : ℝ))))) → (∃ s ∈ Icc a b, Q s ∈ lsph x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
      (∃ s ∈ Icc a' b', Q' s ∈ cbox x ((2 : ℝ) ^ (-(2 * (J : ℝ))))) → (∃ s ∈ Icc a' b', Q' s ∈ lsph x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
      ∃ s ∈ Icc a b, ∃ s' ∈ Icc a' b', intDist E (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) (Q s) (Q' s') ≤
        ENNReal.ofReal (C₅ / J) * (D.len Q a b + X'.len Q' a' b')

/-- Lemma 11.8 for one tube radius, one weight and one finite set `Θ` of points `y`: `hw = 2^{5-ℓ}`, `ρ₁ = 2^{-j}`, `a₀ = λ M`, and `ε₁` is the coefficient of the duration. -/
def SlabContact (ξ : ℝ) (f : Space d → ℝ) (D E : ExtMetric (Space d)) (lam h hw ρ₁ a₀ ε₁ : ℝ) (Θ : Set (Space d)) : Prop :=
  ∀ v : Space d, cbox v (4 * h) ⊆ ringR → ∀ i₀ : Fin d, (∀ x ∈ cbox v h, Real.exp (-ξ * f x) = lam) →
    (∀ x : Space d, |x i₀ - v i₀| ≤ h / 2 → (∀ i, i ≠ i₀ → |x i - v i| ≤ h + hw) → (∃ i, i ≠ i₀ ∧ h + ρ₁ ≤ |x i - v i|) → f x = 0) →
    ∀ (P : ℝ → Space d) (s s' : ℝ), UnitPath ξ f D P s s' →
      (∀ t ∈ Icc s s', |P t i₀ - v i₀| ≤ h / 2 ∧ ∀ i, i ≠ i₀ → |P t i - v i| ≤ h + hw) →
      (P s i₀ = v i₀ - h / 2 ∧ P s' i₀ = v i₀ + h / 2 ∨ P s i₀ = v i₀ + h / 2 ∧ P s' i₀ = v i₀ - h / 2) →
      ∀ y ∈ Θ, y ∈ cbox v (h / 2) → ∃ σ ∈ Icc s s', intDist (discMet ξ f E) (cbox v (2 * h)) (P σ) y ≤ ENNReal.ofReal (a₀ + ε₁ * (s' - s))

/-- The result of the slabs on one side of a mark: a path in `Z` from `A` to `J` with `β - α + B ≤ A₂` has a point which is close to one of the points `y l`, with an error which is a small multiple of the remaining duration. -/
def Approach (ξ : ℝ) (f : Space d → ℝ) (D E : ExtMetric (Space d)) (Z A J : Set (Space d)) (y : ℕ → Space d) (R : ℕ) (B A₂ a₀ ε' : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (α β : ℝ), UnitPath ξ f D P α β → MapsTo P (Icc α β) Z → P α ∈ A → P β ∈ J → β - α + B ≤ A₂ →
    ∃ l < R, ∃ σ ∈ Icc α β, intDist (discMet ξ f E) ringR (P σ) (y l) ≤ ENNReal.ofReal (a₀ + ε' * (β - σ + B))

end NonposCharge.Proofs.Bind
