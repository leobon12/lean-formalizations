import PositiveQMetric.S21.B_EventField
import PositiveQMetric.S21.B_19Discharge
import PositiveQMetric.S08.AttachmentPath

/-!
# R3c and R5 (QAUDIT-9 §F2.2, §G2.4–G2.5; ruling Q39): the output event with the shell contract

Task R5-F3Bundle. The output event of Theorem 13.46 (SV-21.13, `S21BOutputPred`,
`S21/B_EventPred.lean`) quantifies its restoration clause over every fresh hybrid of every
minimizing path (`S21BRestorationAvail`). The paper's event is a local function of the metric
(text 4651–4657, 5081, 5087): Lemma 13.36's thin-shell connector costs with an added unit of slack,
`H = Σ q^k H_k`, and Lemma 13.37 restores deterministically from them. R3c restates the event with
this local **shell contract**; R5 adds the **own-region charge** of each output label (text
5102–5103, "Every visited label pays a confined untouched own-region crossing").

* `s21BShellExcess`, `S21BShellContract`: Lemma 13.36's least all-arm excess of the `k`-th thin
  shell and the discounted series with the unit of slack (QAUDIT-9 §F2.2, verbatim);
* `S21BOwnCharge`: the confined own-region crossing charge (§G2.4, verbatim);
* `S21BOutputPred'`: `S21BOutputPred` with the restoration clause replaced by the path-free shell
  contract, plus the own-region charge (§F2.2 + §G2.4; stated for `X = Space d`);
* `s21B_connectors_of_shellContract`: the contract gives Lemma 13.36's connector conclusion (13.33)
  `B2ShellConnectors` with `H_k = excess_k + 1` (the unit of slack makes the connector exist
  without attainment);
* `s21B_outputPred_of_shell`: **the bridge `S21BOutputPred' → S21BOutputPred`** (§F2.2), through
  `s21B_restorationAvail_of_connectors` (Lemma 13.37 at one outcome) and
  `s21B_restorationAvail_mono`;
* `s21BOutputEvent'`, `s21B_outputEvent_of_shell`: the field-level event and its bridge;
* probes (§C): `s21B_outputPred'_empty_iff` (degenerate `Z = ∅`: both events agree),
  `s21B_not_shellContract_of_lt_one` (vacuity: the contract fails when `Hr < 1`),
  `s21B_ownCharge_of_nonpos` (vacuity: a nonpositive charge is trivial, so `aD q S > 0` matters).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open S19 HigherDimLQGMetric

variable {d : ℕ}

/-! ### The shell excess and the shell contract (R3c, QAUDIT-9 §F2.2) -/

/-- **Lemma 13.36's least all-arm excess of the `k`-th thin shell** (paper 4652–4655): the supremum over
pairs of finite-length `D`-arms crossing the closed shell of the `E`-connection cost inside the shell, less the
charged arm lengths, in units of `s`. -/
def s21BShellExcess (D E : ExtMetric (Space d)) (z : Space d) (R : ℕ → ℝ) (ε : ℝ) (s : ℝ)
    (k : ℕ) : ℝ≥0∞ :=
  ⨆ (Am : ℝ → Space d) (am : ℝ) (bm : ℝ) (_ : b2ShellArm z R k Am am bm) (_ : D.IsCurve Am am bm)
    (_ : D.len Am am bm < ⊤) (Ap : ℝ → Space d) (ap : ℝ) (bp : ℝ) (_ : b2ShellArm z R k Ap ap bp)
    (_ : D.IsCurve Ap ap bp) (_ : D.len Ap ap bp < ⊤),
    (E.internalSetDist (b2Shell z R k) (Subtype.val ⁻¹' (Am '' Icc am bm)) (Subtype.val ⁻¹' (Ap '' Icc ap bp))
      - ENNReal.ofReal ε * (D.len Am am bm + D.len Ap ap bp)) / ENNReal.ofReal s

/-- **The local shell contract of one label** (Lemma 13.37's `H = Σ q^k H_k` with the unit of slack,
`H_k = excess_k + 1`): the discounted series is at most the restoration quantile `Hr`. -/
def S21BShellContract (D E : ExtMetric (Space d)) (z : Space d) (R : ℕ → ℝ) (ε s qR Hr : ℝ) : Prop :=
  ∑' k, ENNReal.ofReal (qR ^ k) * (s21BShellExcess D E z R ε s k + 1) ≤ ENNReal.ofReal Hr

/-! ### The own-region charge (R5, QAUDIT-9 §G2.4) -/

/-- **The confined untouched own-region crossing charge** of the label `j` (centre `zc j`, radius `rad j`) in the
metric `Dz`: every path inside the working region `R j` from the hole `{‖·−zc j‖_∞ ≤ ρ₁ rad j}` to the outside
`{ρ₂ rad j ≤ ‖·−zc j‖_∞}` costs at least `aD·q·S`. -/
def S21BOwnCharge (Dz : ExtMetric (Space d)) (zc : Space d) (rad ρ₁ ρ₂ charge : ℝ) (R : Set (Space d)) : Prop :=
  ∀ x y : Space d, cubicalRadius (x - zc) ≤ ρ₁ * rad → ρ₂ * rad ≤ cubicalRadius (y - zc) →
    ENNReal.ofReal charge ≤ Dz.weightedDistOn (fun _ => 1) R (x, y)

/-! ### The retyped output predicate (R3c + R5) -/

/-- **The output event of SV-21.13 with the local shell contract and the own-region charge**
(`S21BOutputPred'`, QAUDIT-9 §F2.2 with §G2.4's charge clause). The data gain the label geometry `zc`
(centres), the shell radii `Rsh`, the arm charge `εA` (with `qR = εA/(c + εA)` in the bridge), the
labels' radii `rad`, the profile annulus `(ρ₁, ρ₂)` and the charge constant `aD`. The shell and charge
clauses are path-free and sit outside the `∀ O`. Stated for `X = Space d` (the shell contract is a
`Space d` notion). -/
def S21BOutputPred' {ι : Type*} (Dz Ec Df : ExtMetric (Space d)) (K K₁ K₂ : Set (Space d))
    (ξ C c₁ b g q S δ κ c εA qR Hr : ℝ) (f : ι → Space d → ℝ) (R : ι → Set (Space d)) (s : ι → ℝ)
    (zc : ι → Space d) (Rsh : ι → ℕ → ℝ) (rad : ι → ℝ) (ρ₁ ρ₂ aD : ℝ) (Z : Finset ι) : Prop :=
  ENNReal.ofReal (C * (s21SetDist Df K K₁ K₂).toReal - δ * S) ≤ s21SetDist Ec K K₁ K₂ ∧
  (s21SetDist Dz K K₁ K₂).toReal ≤ (s21SetDist Df K K₁ K₂).toReal - g * Z.card * q * S ∧
  (∀ j ∈ Z, S21BShellContract Dz Ec (zc j) (Rsh j) εA (s j) qR Hr) ∧
  (∀ j ∈ Z, S21BOwnCharge Dz (zc j) (rad j) ρ₁ ρ₂ (aD * q * S) (R j)) ∧
  ∀ O : OriginalPath Dz, O.duration = (s21SetDist Dz K K₁ K₂).toReal →
    (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) → O.curve 0 ∈ K₁ → O.curve O.duration ∈ K₂ →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
    κ * Z.card ≤ (s21BActiveSet Ec ξ c₁ b f R Z O.curve O.duration).card

/-! ### From the contract to Lemma 13.36's connectors -/

/-- Under the contract with `qR > 0` every shell's excess is finite. -/
theorem s21B_shellExcess_add_one_ne_top {D E : ExtMetric (Space d)} {z : Space d} {R : ℕ → ℝ}
    {ε s qR Hr : ℝ} (hqR : 0 < qR) (h : S21BShellContract D E z R ε s qR Hr) (k : ℕ) :
    s21BShellExcess D E z R ε s k + 1 ≠ ⊤ := by
  intro htop
  have hle : ENNReal.ofReal (qR ^ k) * (s21BShellExcess D E z R ε s k + 1) ≤ ENNReal.ofReal Hr :=
    (ENNReal.le_tsum (f := fun k => ENNReal.ofReal (qR ^ k) *
      (s21BShellExcess D E z R ε s k + 1)) k).trans h
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hqR k)).ne'] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- **The contract gives the connector conclusion (13.33) of Lemma 13.36** at this outcome, with
`H_k = excess_k + 1`: the unit of slack turns the infimum of the internal set distance into an
actual connecting curve inside the open shell (no attainment needed). -/
theorem s21B_connectors_of_shellContract {D E : ExtMetric (Space d)} {z : Space d} {R : ℕ → ℝ}
    {ε s qR Hr : ℝ} (hs : 0 < s) (hqR : 0 < qR) (h : S21BShellContract D E z R ε s qR Hr) :
    B2ShellConnectors D E z R ε (ENNReal.ofReal s)
      (fun k => s21BShellExcess D E z R ε s k + 1) := by
  intro k Am Ap am bm ap bp hAm hAp hDm hDp hlm hlp
  set A := ENNReal.ofReal ε * (D.len Am am bm + D.len Ap ap bp) with hA
  set I := E.internalSetDist (b2Shell z R k) (Subtype.val ⁻¹' (Am '' Icc am bm))
    (Subtype.val ⁻¹' (Ap '' Icc ap bp)) with hI
  set e := s21BShellExcess D E z R ε s k with he
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hle : (I - A) / ENNReal.ofReal s ≤ e := by
    rw [he, s21BShellExcess]
    exact le_iSup_of_le Am <| le_iSup_of_le am <| le_iSup_of_le bm <| le_iSup_of_le hAm <|
      le_iSup_of_le hDm <| le_iSup_of_le hlm <| le_iSup_of_le Ap <| le_iSup_of_le ap <|
      le_iSup_of_le bp <| le_iSup_of_le hAp <| le_iSup_of_le hDp <| le_iSup_of_le hlp le_rfl
  have hefin : e ≠ ⊤ := fun h' =>
    s21B_shellExcess_add_one_ne_top hqR h k (by rw [← he, h', top_add])
  have hAfin : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hlm.ne, hlp.ne⟩)
  have h1 : I - A ≤ e * ENNReal.ofReal s := (ENNReal.div_le_iff hs0 ENNReal.ofReal_ne_top).mp hle
  have h1' : I - A ≤ ENNReal.ofReal s * e := by rw [mul_comm]; exact h1
  have h2 : I ≤ A + ENNReal.ofReal s * e := le_add_tsub.trans (add_le_add le_rfl h1')
  have h3 : A + ENNReal.ofReal s * e < A + ENNReal.ofReal s * (e + 1) := by
    rw [mul_add, mul_one, ← add_assoc]
    exact ENNReal.lt_add_right
      (ENNReal.add_ne_top.mpr ⟨hAfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hefin⟩) hs0
  obtain ⟨x, hx, y, hy, Q, a, b, hQ, hQV, hQa, hQb, hQlen⟩ :=
    exists_curve_of_internalSetDist_lt E (b2Shell z R k) (h2.trans_lt h3)
  obtain ⟨tm, htm, hxm⟩ := hx
  obtain ⟨tp, htp, hyp⟩ := hy
  exact ⟨tm, htm, tp, htp, Q, a, b, hQ, hQa.trans hxm.symm, hQb.trans hyp.symm, hQV, hQlen.le⟩

/-! ### The bridge `S21BOutputPred' → S21BOutputPred` -/

/-- **R3c's bridge (QAUDIT-9 §F2.2): the retyped event implies PR-SV-21-B's event.** For every
minimizing path `O` of `Dz` and every label `j ∈ Z`, the shell contract gives Lemma 13.36's
connectors (`s21B_connectors_of_shellContract`), Lemma 13.37 at one outcome gives the restoration
for every fresh hybrid (`s21B_restorationAvail_of_connectors`), and monotonicity passes to the common
quantile `Hr` (`s21B_restorationAvail_mono`). Side conditions (deterministic data facts, as in
§F2.2): lower semicontinuity of `Ec`, positive units, `εA, c > 0`, `qR = εA/(c+εA)`, `Hr ≥ 0`;
each label's shells strictly increase below its limiting radius `Rinf j`, its hollow shell region
lies in `R j`, its support lies inside its initial cube, and the endpoint sets lie outside its
limiting cube (the paper's "Also avoid the entire endpoint buffers"; here stated on the pred's own
endpoint sets `K₁ ∪ K₂`, which T4a's design gives from `K_i ⊆ V_i`). The charge clause is dropped. -/
theorem s21B_outputPred_of_shell {ι : Type*} {Dz Ec Df : ExtMetric (Space d)}
    {K K₁ K₂ : Set (Space d)} {ξ C c₁ b g q S δ κ c εA qR Hr ρ₁ ρ₂ aD : ℝ}
    {f : ι → Space d → ℝ} {R : ι → Set (Space d)} {s : ι → ℝ} {zc : ι → Space d}
    {Rsh : ι → ℕ → ℝ} {rad Rinf : ι → ℝ} {Z : Finset ι}
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => Ec p))
    (hs : ∀ j ∈ Z, 0 < s j) (hεA : 0 < εA) (hc : 0 < c) (hqR : qR = εA / (c + εA))
    (hHr : 0 ≤ Hr) (hRsh : ∀ j ∈ Z, StrictMono (Rsh j)) (hRinf : ∀ j ∈ Z, ∀ k, Rsh j k < Rinf j)
    (hwork : ∀ j ∈ Z, ∀ x, Rsh j 0 ≤ linfDist (zc j) x → linfDist (zc j) x < Rinf j → x ∈ R j)
    (hsupp : ∀ j ∈ Z, ∀ x ∈ s21BSupp f j, linfDist (zc j) x < Rsh j 0)
    (hend : ∀ j ∈ Z, ∀ x ∈ K₁ ∪ K₂, Rinf j < linfDist (zc j) x)
    (h : S21BOutputPred' Dz Ec Df K K₁ K₂ ξ C c₁ b g q S δ κ c εA qR Hr f R s zc Rsh rad ρ₁ ρ₂ aD
      Z) :
    S21BOutputPred Dz Ec Df K K₁ K₂ ξ C c₁ b g q S δ κ c qR Hr f R s Z := by
  obtain ⟨h1338, hgain, hshell, -, hpath⟩ := h
  refine ⟨h1338, hgain, fun O hdur hOK hO0 hOT => ?_⟩
  obtain ⟨hvis, hact⟩ := hpath O hdur hOK hO0 hOT
  refine ⟨hvis, hact, fun j hj => ?_⟩
  have hqRpos : 0 < qR := by rw [hqR]; positivity
  have hq1 : qR ≤ 1 := by rw [hqR]; exact (div_le_one (by linarith)).mpr (by linarith)
  have hcon := hshell j hj
  have hconn := s21B_connectors_of_shellContract (hs j hj) hqRpos hcon
  have hsum : ∑' k, ENNReal.ofReal ((εA / (c + εA)) ^ k) *
      (s21BShellExcess Dz Ec (zc j) (Rsh j) εA (s j) k + 1) < ⊤ := by
    rw [← hqR]; exact hcon.trans_lt ENNReal.ofReal_lt_top
  have hav := s21B_restorationAvail_of_connectors hElsc O (zc j) (Rsh j) (hRsh j hj) (hRinf j hj)
    hc hεA (ENNReal.ofReal_pos.mpr (hs j hj)) ENNReal.ofReal_lt_top hconn hsum (hwork j hj)
    (hsupp j hj) (hend j hj _ (Or.inl hO0)) (hend j hj _ (Or.inr hOT))
  rw [← hqR, ENNReal.toReal_ofReal (hs j hj).le] at hav
  exact s21B_restorationAvail_mono hav hq1 ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal hHr hcon) (hs j hj).le le_rfl

/-! ### The field-level event -/

/-- **The retyped output event at the field level** (`s21BOutputEvent` with `S21BOutputPred'`). -/
def s21BOutputEvent' {ι : Type*} (Dm Em : DistRd d → ExtMetric (Space d))
    (Dz : Finset ι → DistRd d → ExtMetric (Space d)) (K : Set (Space d))
    (K₁f K₂f : DistRd d → Set (Space d)) (Sf : DistRd d → ℝ) (sf : ι → DistRd d → ℝ)
    (ξ C c₁ b₀ g q δ κ c εA qR Hr : ℝ) (f : ι → Space d → ℝ) (R : ι → Set (Space d))
    (zc : ι → Space d) (Rsh : ι → ℕ → ℝ) (rad : ι → ℝ) (ρ₁ ρ₂ aD : ℝ)
    (Z : Finset ι) : Set (DistRd d) :=
  {G | S21BOutputPred' (Dz Z G) (Em G) (Dm G) K (K₁f G) (K₂f G) ξ C c₁ (b₀ * q * Sf G) g q
    (Sf G) δ κ c εA qR Hr f R (fun i => sf i G) zc Rsh rad ρ₁ ρ₂ aD Z}

/-- The field-level bridge: at a field `G` with the side conditions of `s21B_outputPred_of_shell`,
the retyped event implies PR-SV-21-B's event. -/
theorem s21B_outputEvent_of_shell {ι : Type*} {Dm Em : DistRd d → ExtMetric (Space d)}
    {Dz : Finset ι → DistRd d → ExtMetric (Space d)} {K : Set (Space d)}
    {K₁f K₂f : DistRd d → Set (Space d)} {Sf : DistRd d → ℝ} {sf : ι → DistRd d → ℝ}
    {ξ C c₁ b₀ g q δ κ c εA qR Hr ρ₁ ρ₂ aD : ℝ} {f : ι → Space d → ℝ} {R : ι → Set (Space d)}
    {zc : ι → Space d} {Rsh : ι → ℕ → ℝ} {rad Rinf : ι → ℝ} {Z : Finset ι} {G : DistRd d}
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => Em G p))
    (hs : ∀ j ∈ Z, 0 < sf j G) (hεA : 0 < εA) (hc : 0 < c) (hqR : qR = εA / (c + εA))
    (hHr : 0 ≤ Hr) (hRsh : ∀ j ∈ Z, StrictMono (Rsh j)) (hRinf : ∀ j ∈ Z, ∀ k, Rsh j k < Rinf j)
    (hwork : ∀ j ∈ Z, ∀ x, Rsh j 0 ≤ linfDist (zc j) x → linfDist (zc j) x < Rinf j → x ∈ R j)
    (hsupp : ∀ j ∈ Z, ∀ x ∈ s21BSupp f j, linfDist (zc j) x < Rsh j 0)
    (hend : ∀ j ∈ Z, ∀ x ∈ K₁f G ∪ K₂f G, Rinf j < linfDist (zc j) x)
    (h : G ∈ s21BOutputEvent' Dm Em Dz K K₁f K₂f Sf sf ξ C c₁ b₀ g q δ κ c εA qR Hr f R zc Rsh rad
      ρ₁ ρ₂ aD Z) :
    G ∈ s21BOutputEvent Dm Em Dz K K₁f K₂f Sf sf ξ C c₁ b₀ g q δ κ c qR Hr f R Z :=
  s21B_outputPred_of_shell (Rinf := Rinf) hElsc hs hεA hc hqR hHr hRsh hRinf hwork hsupp hend h

/-! ### Probes (QAUDIT-9 §C on the retyped event) -/

/-- **Degenerate probe (`Z = ∅`).** With no labels the shell and charge clauses are vacuous, the
restoration clause too, and the two events coincide: `S21BOutputPred' … ∅ ↔ S21BOutputPred … ∅`. -/
theorem s21B_outputPred'_empty_iff {ι : Type*} {Dz Ec Df : ExtMetric (Space d)}
    {K K₁ K₂ : Set (Space d)} {ξ C c₁ b g q S δ κ c εA qR Hr ρ₁ ρ₂ aD : ℝ}
    {f : ι → Space d → ℝ} {R : ι → Set (Space d)} {s : ι → ℝ} {zc : ι → Space d}
    {Rsh : ι → ℕ → ℝ} {rad : ι → ℝ} :
    S21BOutputPred' Dz Ec Df K K₁ K₂ ξ C c₁ b g q S δ κ c εA qR Hr f R s zc Rsh rad ρ₁ ρ₂ aD ∅ ↔
      S21BOutputPred Dz Ec Df K K₁ K₂ ξ C c₁ b g q S δ κ c qR Hr f R s ∅ := by
  constructor
  · rintro ⟨h1, h2, -, -, h5⟩
    exact ⟨h1, h2, fun O a b c' e => ⟨(h5 O a b c' e).1, (h5 O a b c' e).2,
      fun j hj => absurd hj (Finset.notMem_empty j)⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun j hj => absurd hj (Finset.notMem_empty j),
      fun j hj => absurd hj (Finset.notMem_empty j),
      fun O a b c' e => ⟨(h3 O a b c' e).1, (h3 O a b c' e).2.1⟩⟩

/-- **Vacuity probe (the contract is not trivial).** The `k = 0` term of the series is at least the
unit of slack, so the contract fails whenever `Hr < 1`; a large `Hr` is tied to the gain by
`C·gain ≤ 1 + (1−qR)Hr` in the bundle. -/
theorem s21B_not_shellContract_of_lt_one {D E : ExtMetric (Space d)} {z : Space d}
    {R : ℕ → ℝ} {ε s qR Hr : ℝ} (hHr : Hr < 1) : ¬ S21BShellContract D E z R ε s qR Hr := by
  intro h
  have h0 : ENNReal.ofReal (qR ^ 0) * (s21BShellExcess D E z R ε s 0 + 1) ≤ ENNReal.ofReal Hr :=
    (ENNReal.le_tsum (f := fun k => ENNReal.ofReal (qR ^ k) *
      (s21BShellExcess D E z R ε s k + 1)) 0).trans h
  rw [pow_zero, ENNReal.ofReal_one, one_mul] at h0
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Hr := le_add_self.trans h0
  have h2 : ENNReal.ofReal Hr < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hHr
  exact absurd (h1.trans_lt h2) (lt_irrefl _)

/-- **Vacuity probe (the charge needs a positive constant).** A nonpositive charge holds for every
metric, so the charge clause carries information only through `aD q S > 0`. -/
theorem s21B_ownCharge_of_nonpos (Dz : ExtMetric (Space d)) (zc : Space d) {rad ρ₁ ρ₂ charge : ℝ}
    (R : Set (Space d)) (h : charge ≤ 0) : S21BOwnCharge Dz zc rad ρ₁ ρ₂ charge R := by
  intro x y _ _
  rw [ENNReal.ofReal_of_nonpos h]
  exact bot_le

end PositiveQMetric

#print axioms PositiveQMetric.s21B_shellExcess_add_one_ne_top
#print axioms PositiveQMetric.s21B_connectors_of_shellContract
#print axioms PositiveQMetric.s21B_outputPred_of_shell
#print axioms PositiveQMetric.s21B_outputEvent_of_shell
#print axioms PositiveQMetric.s21B_outputPred'_empty_iff
#print axioms PositiveQMetric.s21B_not_shellContract_of_lt_one
#print axioms PositiveQMetric.s21B_ownCharge_of_nonpos
