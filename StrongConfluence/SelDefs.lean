import StrongConfluence.TktShell
import StrongConfluence.TktWeight
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The selection problem, the definitions

| notion | Lean |
|---|---|
| timed path `(γ,t) ∈ C([0,1],ℝ^d) × ℝ` | `TPath d` |
| `K, A, B, L_*`, sites `(z_i,r_i)`, list `f_j`, `H, g, N` (deterministic) | `Q : Plan d ι κ` |
| hypotheses on these data | `Q.Good` |
| deep cube `B̄_{r/8}(z)`, `V_i`, `T_i`, `S̄_i`, inspection cube `B̄_{4r}(z)` | `Q.deep i`, `Q.V i`, `Q.T i`, `Q.Sb i`, `Q.insp i` |
| `f_{i,j}(x) = f_j((x-z_i)/r_i)` | `Q.prof i j` |
| one realization: `D, s_i, b_i, 𝓔_i`, tests at the sites | `S : State d ι κ`; the mark `0` is `none`, the mark `j` is `some j` |
| `i` is active | `∃ j, S.Active i j` |
| occupation of `V` | `occ p V` |
| shortcut, success, admissible family | `Q.Shortcut`, `Q.Success`, `Q.Adm` |
| tie rule, selector | `tie`, `IsLexMin`, `Q.IsSelector` |
| order of the successes | `Q.rank S p i` = number of successes visited before `i`; the `ℓ`-th success has rank `ℓ - 1` |
| `M_ℓ` | `Q.NoCut S ℓ` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal unitInterval

namespace StrongConfluence.Sel
variable {d : ℕ} {ι κ : Type}

/-- A timed path: `γ : [0,1] → ℝ^d` and its duration `t`. -/
abbrev TPath (d : ℕ) : Type := C(I, Space d) × ℝ

/-- The deterministic data of a selection problem. -/
structure Plan (d : ℕ) (ι κ : Type) where
  /-- the closed box -/
  K : Set (Space d)
  /-- the cubes for the end points -/
  A : Set (Space d)
  B : Set (Space d)
  /-- the cap `L_*` for the duration -/
  cap : ℝ
  /-- centre and radius of the sites -/
  z : ι → Space d
  r : ι → ℝ
  /-- the list of profiles at the site `(0,1)` -/
  f : κ → Space d → ℝ
  H : ℝ
  g : ℝ
  /-- the required number of successes -/
  N : ℕ

namespace Plan
variable (Q : Plan d ι κ) (i : ι) (j : κ)

/-- `B̄_{r/8}(z)` -/
def deep : Set (Space d) := cbox (Q.z i) (Q.r i * (1 / 8))
/-- the open shell `V = A(3/4,13/4)` at the site -/
def V : Set (Space d) := Nrm.shl (Q.z i) (Q.r i) (3 / 4) (13 / 4)
/-- the closed shell `T = {5/4 ≤ |x| ≤ 11/4}` at the site -/
def T : Set (Space d) := Nrm.cshl (Q.z i) (Q.r i) (5 / 4) (11 / 4)
/-- the closed shell `S̄ = {3/2 ≤ |x| ≤ 5/2}` at the site -/
def Sb : Set (Space d) := Nrm.cshl (Q.z i) (Q.r i) (3 / 2) (5 / 2)
/-- the inspection cube `B̄_{4r}(z)` -/
def insp : Set (Space d) := cbox (Q.z i) (Q.r i * 4)
/-- `f_{i,j}` -/
def prof (x : Space d) : ℝ := Q.f j ((Q.r i)⁻¹ • (x - Q.z i))

/-- The conditions on the deterministic data. (`K` need not be a box, `A` and `B` need not be cubes or lie in `K`; `N ≤ m` is not needed.) -/
structure Good : Prop where
  K_compact : IsCompact Q.K
  A_closed : IsClosed Q.A
  B_closed : IsClosed Q.B
  r_pos : ∀ i, 0 < Q.r i
  insp_sub : ∀ i, Q.insp i ⊆ Q.K
  insp_disj : ∀ i k, i ≠ k → Disjoint (Q.insp i) (Q.insp k)
  insp_A : ∀ i, Disjoint (Q.insp i) Q.A
  insp_B : ∀ i, Disjoint (Q.insp i) Q.B
  f_cont : ∀ j, Continuous (Q.f j)
  /-- `f_j ∈ C_c(S)`, `S = A(3/2,5/2)` -/
  f_supp : ∀ j, tsupport (Q.f j) ⊆ Nrm.shl 0 1 (3 / 2) (5 / 2)

end Plan

/-- One realization of the field and the marks, as far as the selection sees it. -/
structure State (d : ℕ) (ι κ : Type) where
  D : ExtMetric (Space d)
  /-- the units `s_i` -/
  s : ι → ℝ
  /-- the marks; `none` is the mark `0` -/
  b : ι → Option κ
  /-- the flags of the events `𝓔_i` -/
  E : ι → Prop
  /-- `IT i j`: the metric passes the intersection test for `f_{i,j}` at the site `i` -/
  IT : ι → κ → Prop

/-- The site `i` is active, with the mark `j`. -/
def State.Active (S : State d ι κ) (i : ι) (j : κ) : Prop := S.b i = some j ∧ S.IT i j

/-- Occupation `t ∫₀¹ 1_V(γ(u)) du`. -/
def occ (p : TPath d) (V : Set (Space d)) : ℝ≥0∞ := ENNReal.ofReal p.2 * volume {u : I | p.1 u ∈ V}

/-- `(γ,t)` is a timed path of the problem: in `K`, from `A` to `B`, `0 ≤ t ≤ L_*`, `D(γ(u),γ(v)) ≤ t|u-v|`. -/
structure Timed (Q : Plan d ι κ) (D : ExtMetric (Space d)) (p : TPath d) : Prop where
  mem : ∀ u, p.1 u ∈ Q.K
  left : p.1 0 ∈ Q.A
  right : p.1 1 ∈ Q.B
  nonneg : 0 ≤ p.2
  le_cap : p.2 ≤ Q.cap
  speed : ∀ u v : I, D (p.1 u, p.1 v) ≤ ENNReal.ofReal (p.2 * |(u : ℝ) - v|)

namespace Plan
variable (Q : Plan d ι κ) (S : State d ι κ) (p : TPath d) (i : ι)

/-- (i) the path visits the deep cube. -/
def Visits : Prop := ∃ u, p.1 u ∈ Q.deep i

/-- (iii), the shortcut: there are `u ≤ v` with `γ([u,v]) ⊂ T_i` and `D^{[S̄_i]}(γ(u),γ(v)) ≤ t(v-u) - g s_i`. Written as a sum: a subtraction in `[0,∞]` would be wrong for `t(v-u) < g s_i`. -/
def Shortcut : Prop := ∃ u v : I, u ≤ v ∧ (∀ w ∈ Icc u v, p.1 w ∈ Q.T i) ∧
  intDist S.D (Q.Sb i) (p.1 u) (p.1 v) + ENNReal.ofReal (Q.g * S.s i) ≤ ENNReal.ofReal (p.2 * ((v : ℝ) - u))

/-- `i` is successful for the path. -/
def Success : Prop := Q.Visits p i ∧ occ p (Q.V i) ≤ ENNReal.ofReal (Q.H * S.s i) ∧
  ((S.b i = none ∧ S.E i) ∨ ((∃ j, S.Active i j) ∧ Q.Shortcut S p i))

/-- The path avoids `U_{i,b_i} = {f_{i,b_i} < 0}` at every active site. -/
def Avoids : Prop := ∀ i j, S.Active i j → ∀ u, 0 ≤ Q.prof i j (p.1 u)

/-- the successes of a path -/
def succs : Set ι := {i | Q.Success S p i}

/-- The admissible family: timed paths which avoid the open sets of the active sites and have at least `N` successes. -/
structure Adm : Prop where
  timed : Timed Q S.D p
  avoids : Q.Avoids S p
  count : Q.N ≤ (Q.succs S p).ncard

end Plan

/-! ### The tie rule -/

/-- `p` is the lexicographic minimum of `φ 0, φ 1, …` on `F`: it minimizes each `φ n` among the points of `F` which agree with it before `n`. -/
def IsLexMin {X : Type*} (φ : ℕ → X → ℝ) (F : Set X) (p : X) : Prop := p ∈ F ∧ ∀ n, ∀ q ∈ F, (∀ k < n, φ k q = φ k p) → φ n p ≤ φ n q

/-- The fixed rule: first the duration, then the distances to a fixed dense sequence of timed paths. -/
def tie (d : ℕ) : ℕ → TPath d → ℝ
  | 0 => fun p => p.2
  | n + 1 => fun p => dist p (TopologicalSpace.denseSeq (TPath d) n)

/-- **The selector**: minimal duration, ties broken by `tie`. -/
def Plan.IsSelector (Q : Plan d ι κ) (S : State d ι κ) (p : TPath d) : Prop := IsLexMin (tie d) {p | Q.Adm S p} p

theorem continuous_tie (d n : ℕ) : Continuous (tie d n) := by
  cases n with
  | zero => exact continuous_snd
  | succ n => exact continuous_id.dist continuous_const

theorem tie_sep {p q : TPath d} (h : ∀ n, tie d n p = tie d n q) : p = q := by
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (TPath d)).exists_dist_lt p (half_pos hε)
  have h1 : dist p _ = dist q _ := h (n + 1)
  have h2 := dist_triangle_right p q (TopologicalSpace.denseSeq (TPath d) n)
  linarith

section Lex
variable {X : Type*} {φ : ℕ → X → ℝ} {F F' : Set X} {p q : X}

theorem IsLexMin.eq (hφ : ∀ p q, (∀ n, φ n p = φ n q) → p = q) (hp : IsLexMin φ F p) (hq : IsLexMin φ F q) : p = q := by
  refine hφ p q fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih => exact le_antisymm (hp.2 n q hq.1 fun k hk => (ih k hk).symm) (hq.2 n p hp.1 ih)

/-- The minimum over a family stays the minimum over every smaller family which contains it. -/
theorem IsLexMin.mono (hp : IsLexMin φ F p) (h : F' ⊆ F) (hpF : p ∈ F') : IsLexMin φ F' p := ⟨hpF, fun n q hq => hp.2 n q (h hq)⟩

theorem exists_isLexMin [TopologicalSpace X] [T2Space X] (hφ : ∀ n, Continuous (φ n)) (hF : IsCompact F) (hne : F.Nonempty) : ∃ p, IsLexMin φ F p := by
  -- nested compact sets of successive minimizers
  have step : ∀ (n : ℕ) (G : {G : Set X // IsCompact G ∧ G.Nonempty}), ∃ G' : {G : Set X // IsCompact G ∧ G.Nonempty},
      G'.1 = {x ∈ G.1 | ∀ y ∈ G.1, φ n x ≤ φ n y} := fun n G => by
    obtain ⟨x, hx, hmin⟩ := G.2.1.exists_isMinOn G.2.2 (hφ n).continuousOn
    have h : {x ∈ G.1 | ∀ y ∈ G.1, φ n x ≤ φ n y} = G.1 ∩ ⋂ y ∈ G.1, {x | φ n x ≤ φ n y} := by ext; simp
    have hc : IsCompact {x ∈ G.1 | ∀ y ∈ G.1, φ n x ≤ φ n y} := by
      rw [h]; exact G.2.1.inter_right (isClosed_biInter fun y _ => isClosed_le (hφ n) continuous_const)
    exact ⟨⟨{x ∈ G.1 | ∀ y ∈ G.1, φ n x ≤ φ n y}, hc, ⟨x, hx, fun y hy => hmin hy⟩⟩, rfl⟩
  choose T hT using step
  let G : ℕ → {G : Set X // IsCompact G ∧ G.Nonempty} := fun n => Nat.rec ⟨F, hF, hne⟩ T n
  have hG : ∀ n, (G (n + 1)).1 = {x ∈ (G n).1 | ∀ y ∈ (G n).1, φ n x ≤ φ n y} := fun n => hT n (G n)
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => (G n).1)
    (fun n => by rw [hG]; exact fun x hx => hx.1) (fun n => (G n).2.2) (G 0).2.1 fun n => (G n).2.1.isClosed
  have hp' : ∀ n, p ∈ (G n).1 := mem_iInter.1 hp
  have key : ∀ n, ∀ q ∈ F, (∀ k < n, φ k q = φ k p) → q ∈ (G n).1 := fun n => by
    induction n with
    | zero => exact fun q hq _ => hq
    | succ n ih =>
      intro q hq h
      rw [hG]
      refine ⟨ih q hq fun k hk => h k (hk.trans n.lt_succ_self), fun y hy => ?_⟩
      rw [h n n.lt_succ_self]
      exact (hG n ▸ hp' (n + 1)).2 y hy
  exact ⟨p, hp' 0, fun n q hq h => (hG n ▸ hp' (n + 1)).2 q (key n q hq h)⟩

end Lex

/-! ### Order of the successes and `M_ℓ` -/

/-- The first visit of a set, in the parameter `[0,1]` (`1` if there is no visit). -/
def hit (p : TPath d) (F : Set (Space d)) : I := sInf {u | p.1 u ∈ F}

namespace Plan
variable (Q : Plan d ι κ) (S : State d ι κ) (p : TPath d) (i : ι)

/-- The number of successes whose deep cube is visited before that of `i`. The `ℓ`-th success is the success of rank `ℓ - 1`. -/
def rank : ℕ := {k | Q.Success S p k ∧ hit p (Q.deep k) < hit p (Q.deep i)}.ncard

/-- `M_ℓ`: a selector exists and none of its first `ℓ` successes has a shortcut. -/
def NoCut (ℓ : ℕ) : Prop := ∃ p, Q.IsSelector S p ∧ ∀ i, Q.Success S p i → Q.rank S p i < ℓ → ¬ Q.Shortcut S p i

/-! ### Geometry of the sites -/

variable {Q} {i} {k : ι} {j : κ} {x : Space d}

theorem V_sub (hQ : Q.Good) : Q.V i ⊆ Q.insp i :=
  (Nrm.shl_subset_obox _ _ _ _).trans ((Nrm.obox_subset_cbox _ _).trans (Nrm.cbox_mono _ (mul_le_mul_of_nonneg_left (by norm_num) (hQ.r_pos i).le)))

theorem T_sub (hQ : Q.Good) : Q.T i ⊆ Q.insp i :=
  sdiff_subset.trans (Nrm.cbox_mono _ (mul_le_mul_of_nonneg_left (by norm_num) (hQ.r_pos i).le))

theorem Sb_sub (hQ : Q.Good) : Q.Sb i ⊆ Q.insp i :=
  sdiff_subset.trans (Nrm.cbox_mono _ (mul_le_mul_of_nonneg_left (by norm_num) (hQ.r_pos i).le))

theorem deep_sub (hQ : Q.Good) : Q.deep i ⊆ Q.insp i := Nrm.cbox_mono _ (mul_le_mul_of_nonneg_left (by norm_num) (hQ.r_pos i).le)

theorem T_sub_V (hQ : Q.Good) : Q.T i ⊆ Q.V i := Nrm.cshl_subset_shl _ (hQ.r_pos i) (by norm_num) (by norm_num)

/-- The deep cube is not in `V`. -/
theorem deep_disj_V (hQ : Q.Good) : Disjoint (Q.deep i) (Q.V i) :=
  disjoint_left.2 fun _ h1 h2 => h2.2 (Nrm.cbox_mono _ (mul_le_mul_of_nonneg_left (by norm_num) (hQ.r_pos i).le) h1)

theorem isOpen_V : IsOpen (Q.V i) := Nrm.isOpen_shl _ _ _ _
theorem isClosed_T : IsClosed (Q.T i) := Nrm.isClosed_cshl _ _ _ _
theorem isCompact_Sb : IsCompact (Q.Sb i) := Nrm.isCompact_cshl _ _ _ _
theorem isClosed_deep : IsClosed (Q.deep i) := Nrm.isClosed_cbox _ _

theorem continuous_prof (hQ : Q.Good) (i : ι) (j : κ) : Continuous (Q.prof i j) := (hQ.f_cont j).comp (by fun_prop)

/-- `f_{i,j}` vanishes off the closed shell `S̄_i`. -/
theorem prof_eq_zero (hQ : Q.Good) (hx : x ∉ Q.Sb i) : Q.prof i j x = 0 := by
  by_contra h
  have h1 := hQ.f_supp j (subset_tsupport _ h)
  rw [← Nrm.shl_sim_one (z := Q.z i) (hQ.r_pos i), Nrm.sim_surj (hQ.r_pos i)] at h1
  exact hx (Nrm.shl_subset_cshl _ _ _ _ h1)

/-- `f_{i,j}` vanishes at the inspection cubes of the other sites. -/
theorem prof_eq_zero_of_ne (hQ : Q.Good) (hik : i ≠ k) (hx : x ∈ Q.insp k) : Q.prof i j x = 0 :=
  prof_eq_zero hQ fun h => disjoint_left.1 (hQ.insp_disj i k hik) (Sb_sub hQ h) hx

/-- A success without a shortcut has the mark `0`, and `𝓔_i` holds. -/
theorem Success.zero (h : Q.Success S p i) (hs : ¬ Q.Shortcut S p i) : S.b i = none ∧ S.E i := h.2.2.resolve_right fun h => hs h.2

/-- **The rank orders the successes**: for every `ℓ < ` number of successes there is exactly one success of rank `ℓ`. -/
theorem existsUnique_rank [Finite ι] (hQ : Q.Good) {ℓ : ℕ} (hℓ : ℓ < (Q.succs S p).ncard) : ∃! i, Q.Success S p i ∧ Q.rank S p i = ℓ := by
  classical
  have hfin : (Q.succs S p).Finite := toFinite _
  have hhit : ∀ i, Q.Success S p i → p.1 (hit p (Q.deep i)) ∈ Q.deep i := fun i hi =>
    ((isClosed_deep.preimage p.1.continuous).isCompact.isLeast_sInf hi.1).1
  have hinj : ∀ i k, Q.Success S p i → Q.Success S p k → hit p (Q.deep i) = hit p (Q.deep k) → i = k := fun i k hi hk h => by
    by_contra hne
    exact disjoint_left.1 (hQ.insp_disj i k hne) (deep_sub hQ (hhit i hi)) (deep_sub hQ (h ▸ hhit k hk))
  have hlt : ∀ i k, Q.Success S p i → hit p (Q.deep i) < hit p (Q.deep k) → Q.rank S p i < Q.rank S p k := fun i k hi h =>
    ncard_lt_ncard ⟨fun l hl => ⟨hl.1, hl.2.trans h⟩, fun h2 => lt_irrefl _ (h2 (show i ∈ {l | _} from ⟨hi, h⟩)).2⟩ (toFinite _)
  have hrinj : ∀ i k, Q.Success S p i → Q.Success S p k → Q.rank S p i = Q.rank S p k → i = k := fun i k hi hk h => by
    rcases lt_trichotomy (hit p (Q.deep i)) (hit p (Q.deep k)) with h1 | h1 | h1
    · exact absurd h (hlt i k hi h1).ne
    · exact hinj i k hi hk h1
    · exact absurd h (hlt k i hk h1).ne'
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := hfin.toFinset) (t := Finset.range (Q.succs S p).ncard) (fun i _ => Q.rank S p i)
    (fun i hi => Finset.mem_range.2 (ncard_lt_ncard ⟨fun l hl => hl.1, fun h2 => lt_irrefl _ (h2 (show i ∈ {l | Q.Success S p l} from hfin.mem_toFinset.1 hi)).2⟩ hfin))
    (fun i k hi hk h => hrinj i k (hfin.mem_toFinset.1 hi) (hfin.mem_toFinset.1 hk) h)
    (by rw [Finset.card_range, ncard_eq_toFinset_card _ hfin])
  obtain ⟨i, hi, h⟩ := hsurj ℓ (Finset.mem_range.2 hℓ)
  exact ⟨i, ⟨hfin.mem_toFinset.1 hi, h.symm⟩, fun k hk => hrinj k i hk.1 (hfin.mem_toFinset.1 hi) (hk.2.trans h)⟩

end Plan
end StrongConfluence.Sel
