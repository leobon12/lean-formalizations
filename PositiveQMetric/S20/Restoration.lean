import PositiveQMetric.S20.CutNeighbourhoods

/-!
# One fixed depth gives uniform inactive restoration (SV-20.18–SV-20.20)

Proposition 13.42, paper pp. 93–94, text lines 4905–4925, in the charged local form of
SV-20.21 (`LocalChronologicalContract`, PR-SV-20-B's vocabulary).

The protected tree (SV-20.10) is the data `S20MarkedTree`: its intrinsic distance `dT`
with actual routes, the inverse modulus of SV-20.12 (`modulus`), the marks with their two
cuts and closed branches, the strict mark tests `dT(u,v) < c₀ a_R`, `a_R < D(u,v)`, and the
no-full-mark property (13.35) stated through branches: the unique tree route from `x` to
`y` contains the full protected middle `[u_R, v_R]` exactly when `x` lies in the outer
branch of `u_R` and `y` in the outer branch of `v_R`.

SIMPLER (replaces the subsequence extraction of SV-20.18 and the limiting path of
SV-20.19): the short middle selected by SV-20.17 is confined to the annular buffer by the
untouched exit strips; if its two anchors are separated by a mark, the depth-`n` gates at
the two cuts (chosen inside fixed separated neighbourhoods) produce, by
`S20BracketData.cut_contact`, ordered actual contacts near `u_R` and `v_R` with weighted
access `η + λ ε_T` to the cuts. Their interval is a charged active interval, which is
excluded. Otherwise (13.35) gives the original restoration. All "large depth"
requirements are explicit numerical hypotheses on the fixed data.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- The protected tree of SV-20.10 with its marks, as used by the contract. -/
structure S20MarkedTree {d : ℕ} (E D : ExtMetric (Space d)) (U T : Set (Space d))
    (c₀ δtree : ℝ) where
  dT : Space d → Space d → ℝ
  ι : Type
  fin : Fintype ι
  u : ι → Space d
  v : ι → Space d
  Lu : ι → Set (Space d)
  Ru : ι → Set (Space d)
  Lv : ι → Set (Space d)
  Rv : ι → Set (Space d)
  aR : ι → ℝ
  T_sub_U : T ⊆ U
  /-- actual tree routes of original length at most `dT` -/
  routes : ∀ x ∈ T, ∀ y ∈ T, ∃ Q : Path (E.pt x) (E.pt y),
    (∀ t, E.val (Q t) ∈ T) ∧ pathLength Q ≤ ENNReal.ofReal (dT x y)
  /-- the tree inverse modulus (13.36), SV-20.12 -/
  modulus : ∀ ε > 0, ∃ ζ > 0, ∀ x y (hx : x ∈ U) (hy : y ∈ U), x ∈ T → y ∈ T →
    E.internal U (⟨x, hx⟩, ⟨y, hy⟩) < ENNReal.ofReal ζ → dT x y < ε
  u_mem : ∀ i, u i ∈ T
  v_mem : ∀ i, v i ∈ T
  v_in_Ru : ∀ i, v i ∈ Ru i
  Lu_sub_T : ∀ i, Lu i ⊆ T
  Rv_sub_T : ∀ i, Rv i ⊆ T
  Lv_sub_T : ∀ i, Lv i ⊆ T
  Ru_sub_T : ∀ i, Ru i ⊆ T
  Lu_sub_Lv : ∀ i, Lu i ⊆ Lv i
  /-- the route through a cut: tails are dominated by the whole route -/
  cut_mono_u : ∀ i, ∀ x ∈ Lu i, ∀ y ∈ Ru i, dT x (u i) ≤ dT x y
  cut_mono_v : ∀ i, ∀ x ∈ Lv i, ∀ y ∈ Rv i, dT x (v i) ≤ dT x y
  dT_nonneg : ∀ x y, 0 ≤ dT x y
  aR_pos : ∀ i, 0 < aR i
  mark_len : ∀ i, dT (u i) (v i) < c₀ * aR i
  mark_lower : ∀ i, ENNReal.ofReal (aR i) < D (u i, v i)
  /-- (13.35) in branch form -/
  unmarked : ∀ x y (hx : x ∈ U) (hy : y ∈ U), x ∈ T → y ∈ T →
    (∀ i, ¬ (x ∈ Lu i ∧ y ∈ Rv i)) → E.internal U (⟨x, hx⟩, ⟨y, hy⟩) < ENNReal.ofReal δtree

/-- Fixed (depth-independent) neighbourhood data at one oriented cut, as produced by
`s20_exists_cut_neighbourhoods`. -/
structure S20CutFixed {d : ℕ} (c : Space d) (left right : Set (Space d)) where
  θ : ℝ
  δ : ℝ
  FL : Set (Space d)
  FR : Set (Space d)
  NL : Set (Space d)
  NR : Set (Space d)
  FL_closed : IsClosed FL
  FR_closed : IsClosed FR
  FL_out : Disjoint FL (obox c (θ / 2))
  sepFF : ∀ x ∈ FL, ∀ y ∈ FR, δ ≤ dist x y
  sepNF : ∀ x ∈ NL, ∀ y ∈ FR, δ ≤ dist x y
  sepFN : ∀ x ∈ FL, ∀ y ∈ NR, δ ≤ dist x y
  farL : ∀ x ∈ left, x ∉ obox c θ → ∀ y, dist y x ≤ δ → y ∈ FL
  farR : ∀ x ∈ right, x ∉ obox c θ → ∀ y, dist y x ≤ δ → y ∈ FR
  NL_open : IsOpen NL
  NR_open : IsOpen NR
  left_sub : left ⊆ NL
  right_sub : right ⊆ NR

namespace S20BracketData

variable {d : ℕ} (K : S20BracketData d)

/-- Weighted cost of a tree route. -/
theorem route_weighted {c₀ δtree : ℝ} (MT : S20MarkedTree K.E K.D K.U K.T c₀ δtree)
    {x y : Space d} (hx : x ∈ K.T) (hy : y ∈ K.T) :
    K.E.weightedDistOn K.w (s20W d) (x, y) ≤ ENNReal.ofReal (K.lam * MT.dT x y) := by
  obtain ⟨Q, hQT, hQL⟩ := MT.routes x hx y hy
  let P : ℝ → Space d := fun t => K.E.val (Q.extend t)
  have hP : K.E.IsCurve P 0 1 := ⟨zero_le_one, Q.continuous_extend.continuousOn⟩
  have hPW : MapsTo P (Icc (0 : ℝ) 1) (s20W d) := fun t _ => K.hT (hQT _)
  have h0 : P 0 = x := by simp [P]
  have h1 : P 1 = y := by simp [P]
  calc K.E.weightedDistOn K.w (s20W d) (x, y) = K.E.weightedDistOn K.w (s20W d) (P 0, P 1) := by
        rw [h0, h1]
    _ ≤ K.E.weightedLen K.w P 0 1 := K.E.weightedDistOn_le_weightedLen K.w _ hP hPW
    _ ≤ ENNReal.ofReal K.lam * K.E.len P 0 1 :=
        HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
          (w := K.w ∘ K.E.val) (P := K.E.pt ∘ P) (fun t _ => K.hwT _ (hQT _))
    _ ≤ ENNReal.ofReal K.lam * ENNReal.ofReal (MT.dT x y) := mul_le_mul_right hQL _
    _ = ENNReal.ofReal (K.lam * MT.dT x y) := (ENNReal.ofReal_mul K.hlam.le).symm

/-- Plain metric bound along a tree route. -/
theorem route_dist {c₀ δtree : ℝ} (MT : S20MarkedTree K.E K.D K.U K.T c₀ δtree)
    {x y : Space d} (hx : x ∈ K.T) (hy : y ∈ K.T) :
    K.E (x, y) ≤ ENNReal.ofReal (MT.dT x y) := by
  obtain ⟨Q, -, hQL⟩ := MT.routes x hx y hy
  exact (edist_le_pathLength Q).trans hQL

/-- A selected contact with weighted access `η + λ ε` and metric access `η + ε` to a
cut point `c`. -/
def CutAcc (P : ℝ → Space d) (s : ℝ) (c : Space d) (ε : ℝ) : Prop :=
  P s ∈ K.H ∧ K.E.weightedDistOn K.w (s20W d) (P s, c) ≤ ENNReal.ofReal (K.η + K.lam * ε) ∧
    K.E (P s, c) < ENNReal.ofReal (K.η + ε)

/-- An access `< η` to an anchor `k ∈ T` with `dT k c < ε` gives a cut access. -/
theorem cutAcc_of_anchor {c₀ δtree : ℝ} (MT : S20MarkedTree K.E K.D K.U K.T c₀ δtree)
    (hη : 0 ≤ K.η) {P : ℝ → Space d} {s : ℝ} {k c : Space d} {ε : ℝ} (hk : k ∈ K.T)
    (hc : c ∈ K.T) (hPs : P s ∈ K.H) (hkH : k ∈ K.H)
    (hacc : K.E.internal K.H (⟨P s, hPs⟩, ⟨k, hkH⟩) < ENNReal.ofReal K.η)
    (hdT0 : 0 ≤ MT.dT k c) (hdT : MT.dT k c < ε) : K.CutAcc P s c ε := by
  have hε : 0 ≤ ε := hdT0.trans hdT.le
  refine ⟨hPs, ?_, ?_⟩
  · calc K.E.weightedDistOn K.w (s20W d) (P s, c)
        ≤ K.E.weightedDistOn K.w (s20W d) (P s, k) + K.E.weightedDistOn K.w (s20W d) (k, c) :=
          HigherDimLQGMetric.weylDistOn_triangle (w := K.w ∘ K.E.val) (S := K.E.pt '' _) _ _ _
      _ ≤ ENNReal.ofReal K.η + ENNReal.ofReal (K.lam * MT.dT k c) :=
          add_le_add ((s20_weighted_access_le K.E K.H_sub_W K.hw_hi ⟨P s, hPs⟩ ⟨k, hkH⟩).trans
            hacc.le) (K.route_weighted MT hk hc)
      _ ≤ ENNReal.ofReal (K.η + K.lam * ε) := by
          rw [← ENNReal.ofReal_add hη (mul_nonneg K.hlam.le hdT0)]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [K.hlam]
  · calc K.E (P s, c) ≤ K.E (P s, k) + K.E (k, c) := K.E.triangle _ _ _
      _ < ENNReal.ofReal K.η + ENNReal.ofReal ε :=
          ENNReal.add_lt_add_of_lt_of_le
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (K.route_dist MT hk hc))
            ((K.E.le_internal K.H (⟨P s, hPs⟩, ⟨k, hkH⟩)).trans_lt hacc)
            ((K.route_dist MT hk hc).trans (ENNReal.ofReal_le_ofReal hdT.le))
      _ = ENNReal.ofReal (K.η + ε) := (ENNReal.ofReal_add hη hε).symm

theorem cutAcc_mono {P : ℝ → Space d} {s : ℝ} {c : Space d} {ε ε' : ℝ}
    (h : K.CutAcc P s c ε) (hεε' : ε ≤ ε') : K.CutAcc P s c ε' :=
  ⟨h.1, h.2.1.trans (ENNReal.ofReal_le_ofReal (by nlinarith [K.hlam])),
    h.2.2.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- A direct access `< η` to the cut itself. -/
theorem cutAcc_of_direct (_hη : 0 ≤ K.η) {P : ℝ → Space d} {s : ℝ} {c : Space d} {ε : ℝ}
    (hε : 0 ≤ ε) (hPs : P s ∈ K.H) (hcH : c ∈ K.H)
    (hacc : K.E.internal K.H (⟨P s, hPs⟩, ⟨c, hcH⟩) < ENNReal.ofReal K.η) :
    K.CutAcc P s c ε := by
  refine ⟨hPs, ?_, ?_⟩
  · exact (s20_weighted_access_le K.E K.H_sub_W K.hw_hi ⟨P s, hPs⟩ ⟨c, hcH⟩).trans
      (hacc.le.trans (ENNReal.ofReal_le_ofReal (by nlinarith [K.hlam])))
  · exact ((K.E.le_internal K.H (⟨P s, hPs⟩, ⟨c, hcH⟩)).trans_lt hacc).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))

end S20BracketData

#print axioms S20BracketData.cutAcc_of_anchor

namespace S20BracketData

variable {d : ℕ} (K : S20BracketData d)

/-- Extending a single contact time to a short nondegenerate interval with arbitrarily
small canonical connection cost. -/
theorem extend_contact {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (ha1 : a < 1) (hPa : K.t₁ < s20Rad (P a) ∧ s20Rad (P a) < K.t₂) {ε : ℝ} (hε : 0 < ε)
    (hUW : K.U ⊆ s20W d) :
    ∃ a' : ℝ, a < a' ∧ a' ≤ 1 ∧ ∃ hPa : P a ∈ s20W d, ∃ hPa' : P a' ∈ s20W d,
      P a' ∈ K.U ∧ K.E.internal (s20W d) (⟨P a, hPa⟩, ⟨P a', hPa'⟩) < ENNReal.ofReal ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  -- continuity of the radius at `a`
  have hc := (s20_rad_cont_on hP) a ha
  have hopen : Ioo K.t₁ K.t₂ ∈ 𝓝 (s20Rad (P a)) := Ioo_mem_nhds hPa.1 hPa.2
  obtain ⟨κ₁, hκ₁, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hc hopen)
  -- small mass near `a`
  set m' : ℝ := K.lam * ε / ((K.C : ℝ) + 1) with hm'
  have hm'pos : 0 < m' := div_pos (mul_pos K.hlam hε) (by positivity)
  haveI := hadm.1
  haveI := hadm.2.1
  obtain ⟨κ₂, hκ₂, hsmall⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_measure_Icc μ a).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hm'pos)))
  set κ : ℝ := min (min κ₁ κ₂) (1 - a) / 2 with hκ
  have hκpos : 0 < κ := by
    have : 0 < min (min κ₁ κ₂) (1 - a) := lt_min (lt_min hκ₁ hκ₂) (by linarith)
    linarith
  have hκ₁' : κ < κ₁ := by
    have : min (min κ₁ κ₂) (1 - a) ≤ κ₁ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hκ₂' : κ < κ₂ := by
    have : min (min κ₁ κ₂) (1 - a) ≤ κ₂ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hκa : κ < 1 - a := by
    have : min (min κ₁ κ₂) (1 - a) ≤ 1 - a := min_le_right _ _
    linarith
  set a' := a + κ
  have hrad : ∀ r ∈ Icc a a', K.t₁ < s20Rad (P r) ∧ s20Rad (P r) < K.t₂ := fun r hr => by
    have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hr.1, by linarith [hr.2]⟩
    have := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2], hr01⟩
    exact this
  have hU' : MapsTo P (Icc a a') K.U := fun r hr =>
    K.hU' _ (hrad r hr).1.le (by linarith [(hrad r hr).2])
  have hD := s20_isCurve_of_admissible K.D hadm K.hlam ha.1 (by linarith) (by linarith) hU'
    (fun r _ => K.hw_lo _)
  have hE := s20_isCurve_of_comparison K.E K.D K.hEC hD
  have hmass : μ (Icc a a') ≤ ENNReal.ofReal m' := by
    refine (measure_mono (Icc_subset_Icc (by linarith) le_rfl)).trans (hsmall ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_pos hκpos]
    exact hκ₂'
  have hlenD := s20_len_bound K.hlam (s20_len_le_of_admissible K.D hadm ha.1 (by linarith)
    (by linarith) hU' (fun r _ => K.hw_lo _)) hmass
  have hlenE : K.E.len P a a' ≤ ENNReal.ofReal ((K.C : ℝ) * (m' / K.lam)) :=
    (s20_len_le_of_comparison K.E K.D K.hEC P a a').trans
      ((mul_le_mul_right hlenD _).trans (s20_coe_mul_ofReal _ _).le)
  have hval : (K.C : ℝ) * (m' / K.lam) < ε := by
    rw [hm', mul_div_assoc, mul_div_cancel_left₀ _ K.hlam.ne']
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [K.C.coe_nonneg]
  refine ⟨a', by linarith, by linarith, hUW (hU' ⟨le_rfl, by linarith⟩),
    hUW (hU' ⟨by linarith, le_rfl⟩), hU' ⟨by linarith, le_rfl⟩, ?_⟩
  calc K.E.internal (s20W d) _ ≤ K.E.len P a a' :=
        K.E.internal_le_len (s20W d) hE (fun r hr => hUW (hU' hr))
    _ ≤ _ := hlenE
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hval

end S20BracketData

#print axioms S20BracketData.extend_contact

namespace S20BracketData

variable {d : ℕ} (K : S20BracketData d)

/-- SV-20.18–SV-20.20 at one depth: under explicit "large depth" inequalities on the fixed
data, the local chronological contract holds with threshold `b` and restoration budget
`ε` (= `ε₀/2`). Inputs: the depth data `K` (SV-20.14–.16 and the entry gates of SV-20.11),
the marked tree `MT` (SV-20.10, with the inverse modulus of SV-20.12), the fixed cut
neighbourhoods `Fu, Fv` (`s20_exists_cut_neighbourhoods`) and the depth gates `gu, gv` at
the two cuts of every mark (SV-20.11). -/
theorem fixed_depth_contract {E' D' : ExtMetric (Space d)} {U' T' : Set (Space d)}
    (hE : K.E = E') (hD : K.D = D') (hU : K.U = U') (hT : K.T = T')
    {c₀ δtree : ℝ} (MT : S20MarkedTree E' D' U' T' c₀ δtree)
    (Fu : ∀ i, S20CutFixed (MT.u i) (MT.Lu i) (MT.Ru i))
    (Fv : ∀ i, S20CutFixed (MT.v i) (MT.Lv i) (MT.Rv i))
    (gu : ∀ i, S20CutGate K.E (MT.u i) (MT.Lu i) (MT.Ru i) (closure K.N) K.H (Fu i).NL
      (Fu i).NR K.B K.η (Fu i).θ)
    (gv : ∀ i, S20CutGate K.E (MT.v i) (MT.Lv i) (MT.Rv i) (closure K.N) K.H (Fv i).NL
      (Fv i).NR K.B K.η (Fv i).θ)
    {εN εT δsm δbig bar ζ : ℝ} (hδsm : 0 < δsm) (hδbig : 0 ≤ δbig) (hεN : 0 ≤ εN)
    (hεT : 0 ≤ εT)
    (hUW : U' ⊆ s20W d)
    (hbar : ∀ x y, x ∈ U' → y ∈ U' → E' (x, y) < ENNReal.ofReal bar → dist x y < δsm)
    (hζ : ∀ x y (hx : x ∈ U') (hy : y ∈ U'), x ∈ T' → y ∈ T' →
      E'.internal U' (⟨x, hx⟩, ⟨y, hy⟩) < ENNReal.ofReal ζ → MT.dT x y < εT)
    (hDlsc : ∀ i x y, dist x (MT.u i) < δsm + δbig → dist y (MT.v i) < δsm + δbig →
      ENNReal.ofReal (MT.aR i) < D' (x, y))
    (hδu : ∀ i, δsm ≤ (Fu i).δ) (hδv : ∀ i, δsm ≤ (Fv i).δ)
    (huv : ∀ i, 2 * (δsm + δbig) ≤ dist (MT.u i) (MT.v i))
    (hLu_v : ∀ i, Disjoint (MT.Lu i) (obox (MT.v i) (Fv i).θ))
    (hv_u : ∀ i, MT.v i ∉ obox (MT.u i) (Fu i).θ)
    (hnear_u : ∀ i, ∀ x ∈ T', x ∈ obox (MT.u i) (Fu i).θ → MT.dT x (MT.u i) < εN)
    (hnear_v : ∀ i, ∀ x ∈ T', x ∈ obox (MT.v i) (Fv i).θ → MT.dT x (MT.v i) < εN)
    (hboxu : ∀ i x, x ∈ obox (MT.u i) (Fu i).θ → dist x (MT.u i) < δbig)
    (hboxv : ∀ i x, x ∈ obox (MT.v i) (Fv i).θ →
      dist x (MT.v i) < δbig ∧ δsm + dist x (MT.v i) ≤ (Fu i).δ)
    (hM : (K.C : ℝ) * (K.A / K.a₀) ≤ K.M) (hB : (K.C : ℝ) * (K.A / K.lam) ≤ K.B)
    (hη₀ : 0 ≤ K.η₀) (hη : 0 ≤ K.η) (hLT : 0 ≤ K.LT)
    {cA b T₀ ε : ℝ} (hcA : 0 < cA) (hcsh : K.csh ≤ cA) (hb : 0 < b) (h2b : 2 * b ≤ 1)
    (hbgap : b < K.a₀ * K.agap) (hbcoll : b < K.a₀ * K.acoll) (hbout : b < K.a₀ * K.aout)
    (hbT : b < T₀ * K.lam)
    (hcore : 2 * K.η₀ + 2 * K.η + K.lam * K.LT < cA * (K.a₀ * K.agap))
    (hlong : 2 * K.η + K.lam * K.LT < cA * (T₀ * K.lam))
    (hin_mass : T₀ * K.lam < K.a₀ * K.ain) (hout_mass : T₀ * K.lam < K.a₀ * K.aout)
    (hBcap : (K.C : ℝ) * (T₀ * K.lam / K.lam) ≤ K.B)
    (hexc_bar : (K.C : ℝ) * (T₀ * K.lam / K.a₀) < bar)
    (hacc_bar : K.η + εT < bar)
    (hmod : 2 * K.η + (K.C : ℝ) * (T₀ * K.lam / K.a₀) < ζ)
    (hratio : ∀ i, 2 * (K.η + K.lam * (εN + εT)) + K.lam * (c₀ * MT.aR i) ≤
      cA * (K.lam * MT.aR i))
    (hbmark : ∀ i, b < K.lam * MT.aR i)
    (hrestore : 2 * K.η + δtree < ε) :
    S20.LocalChronologicalContract K.E K.D K.w K.f K.U (s20W d) cA b ε := by
  subst hE hD hU hT
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  haveI := MT.fin
  intro P μ hP hadm hP0 hP1 hvis
  by_cases hact : S20.LocalActiveWithOwnCharge K.E K.w K.U (s20W d) cA b P μ
  · exact Or.inl hact
  right
  obtain ⟨a, t, ha0, hat, ht1, hbr, hga, hgt, hmass⟩ :=
    K.inactive_has_short_germ_middle hM hB hη₀ hη hLT hcA hcsh hb h2b hbgap hbcoll hbout hbT
      hcore hlong hP hadm hP0 hP1 hvis hact
  obtain ⟨k₁, hk₁T, hPaH, hk₁H, hacc₁⟩ := hga
  obtain ⟨k₂, hk₂T, hPtH, hk₂H, hacc₂⟩ := hgt
  have hρa := K.hH hPaH
  have hρt := K.hH hPtH
  have hT0pos : 0 < T₀ * K.lam := hb.trans hbT
  -- Step 1 (SV-20.18): the short middle is confined to the annular buffer
  have hmassle : ∀ α β, a ≤ α → β ≤ t → μ (Icc α β) ≤ ENNReal.ofReal (T₀ * K.lam) :=
    fun α β hα hβ => (measure_mono (Icc_subset_Icc hα hβ)).trans hmass
  have hconf : ∀ r ∈ Icc a t, K.i₁ < s20Rad (P r) ∧ s20Rad (P r) < K.e₂ := by
    intro r hr
    have hPc : ContinuousOn P (Icc a r) := hP.mono (Icc_subset_Icc ha0 (hr.2.trans ht1))
    constructor
    · by_contra hle
      push Not at hle
      obtain ⟨α, β, hα, hαβ, hβ, hrα, hrβ, hbet⟩ := s20_down_crossing hr.1
        (s20_rad_cont_on hPc) K.hi.1 (by linarith [hρa.1, K.hi.2]) hle
      have havoid : ∀ u ∈ Icc α β, P u ∉ closure K.N := fun u hu hN => by
        have := (K.hZ (Or.inr hN)).1
        linarith [(hbet u hu).2, K.hi.2]
      have hU' : MapsTo P (Icc α β) K.U := fun u hu =>
        K.hU _ (hbet u hu).1 (by linarith [(hbet u hu).2, K.hi.2, K.ht₁₂])
      have hlen := s20_len_le_of_admissible K.D hadm (ha0.trans hα) hαβ.le
        (hβ.trans (hr.2.trans ht1)) hU' (fun u hu => K.hw_off _ (havoid u hu))
      have hm : ENNReal.ofReal (K.a₀ * K.ain) ≤ μ (Icc α β) := by
        rw [ENNReal.ofReal_mul K.ha₀.le]
        exact (mul_le_mul_right ((K.hin _ _ hrα hrβ).trans (K.D.le_len P hαβ.le)) _).trans hlen
      have := hm.trans (hmassle α β hα (hβ.trans hr.2))
      exact absurd ((ENNReal.ofReal_le_ofReal_iff hT0pos.le).mp this) (not_le.mpr hin_mass)
    · by_contra hle
      push Not at hle
      obtain ⟨α, β, hα, hαβ, hβ, hrα, hrβ, hbet⟩ := s20_up_crossing hr.1
        (s20_rad_cont_on hPc) h9 (by linarith [hρa.2]) hle
      have havoid : ∀ u ∈ Icc α β, P u ∉ closure K.N := fun u hu hN => by
        have := (K.hZ (Or.inr hN)).2
        linarith [(hbet u hu).1]
      have hU' : MapsTo P (Icc α β) K.U := fun u hu =>
        K.hU' _ (by linarith [(hbet u hu).1, K.ht₁₂]) (hbet u hu).2
      have hlen := s20_len_le_of_admissible K.D hadm (ha0.trans hα) hαβ.le
        (hβ.trans (hr.2.trans ht1)) hU' (fun u hu => K.hw_off _ (havoid u hu))
      have hm : ENNReal.ofReal (K.a₀ * K.aout) ≤ μ (Icc α β) := by
        rw [ENNReal.ofReal_mul K.ha₀.le]
        exact (mul_le_mul_right ((K.hout _ _ hrα hrβ).trans (K.D.le_len P hαβ.le)) _).trans hlen
      have := hm.trans (hmassle α β hα (hβ.trans hr.2))
      exact absurd ((ENNReal.ofReal_le_ofReal_iff hT0pos.le).mp this) (not_le.mpr hout_mass)
  have hmidU : MapsTo P (Icc a t) K.U := fun r hr =>
    K.hU _ (hconf r hr).1.le (hconf r hr).2.le
  have hmidW : MapsTo P (Icc a t) (s20W d) := fun r hr => by
    show s20Rad (P r) < 4
    linarith [(hconf r hr).2]
  have hXnn : 0 ≤ (K.C : ℝ) * (T₀ * K.lam / K.a₀) :=
    mul_nonneg K.C.coe_nonneg (div_nonneg hT0pos.le K.ha₀.le)
  have hbarpos : 0 < bar := lt_of_le_of_lt hXnn hexc_bar
  -- exterior excursions are short
  have hexcD : ∀ s s', a ≤ s → s < s' → s' ≤ t → (∀ r ∈ Ioo s s', P r ∉ closure K.N) →
      K.E.len P s s' ≤ ENNReal.ofReal ((K.C : ℝ) * (T₀ * K.lam / K.a₀)) := by
    intro s s' hs hss' hs' hfree
    have hlen := s20_excursion_len K.D hadm K.hlam K.hw_lo K.ha₀.le (ha0.trans hs) hss'
      (hs'.trans ht1) (hmidU.mono_left (Icc_subset_Icc hs hs'))
      (fun r hr => K.hw_off _ (hfree r hr))
    have hD := s20_len_bound K.ha₀ hlen (hmassle s s' hs hs')
    exact (s20_len_le_of_comparison K.E K.D K.hEC P s s').trans
      ((mul_le_mul_right hD _).trans (s20_coe_mul_ofReal _ _).le)
  have hexc : ∀ s s', a ≤ s → s ≤ s' → s' ≤ t → (∀ r ∈ Ioo s s', P r ∉ closure K.N) →
      dist (P s) (P s') < δsm := by
    intro s s' hs hss' hs' hfree
    rcases eq_or_lt_of_le hss' with h | h
    · rw [h, dist_self]; exact hδsm
    · have hE : K.E (P s, P s') < ENNReal.ofReal bar :=
        ((K.E.le_len P h.le).trans (hexcD s s' hs h hs' hfree)).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff hbarpos).mpr hexc_bar)
      exact hbar _ _ (hmidU ⟨hs, h.le.trans hs'⟩) (hmidU ⟨hs.trans h.le, hs'⟩) hE
  -- closeness from small canonical access
  have hclose : ∀ {s : ℝ} {c : Space d}, s ∈ Icc a t → c ∈ K.T →
      K.E (P s, c) < ENNReal.ofReal (K.η + εT) → dist (P s) c < δsm := fun hs hc hE =>
    hbar _ _ (hmidU hs) (MT.T_sub_U hc) (hE.trans_le (ENNReal.ofReal_le_ofReal hacc_bar.le))
  have hPa_close : dist (P a) k₁ < δsm :=
    hclose ⟨le_rfl, hat⟩ hk₁T (((K.E.le_internal K.H (⟨P a, hPaH⟩, ⟨k₁, hk₁H⟩)).trans_lt
      hacc₁).trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have hPt_close : dist (P t) k₂ < δsm :=
    hclose ⟨hat, le_rfl⟩ hk₂T (((K.E.le_internal K.H (⟨P t, hPtH⟩, ⟨k₂, hk₂H⟩)).trans_lt
      hacc₂).trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  -- excursion contacts give cut accesses through the tree modulus
  have hexc_acc : ∀ {c : Space d} {left right : Set (Space d)} (hcT : c ∈ K.T)
      (hleftT : left ⊆ K.T) (hrightT : right ⊆ K.T)
      (hmono : ∀ x ∈ left, ∀ y ∈ right, MT.dT x c ≤ MT.dT x y)
      {α β s s' τL τR : ℝ} (_hα : a ≤ α) (_hβ : β ≤ t) (hτL : α ≤ τL) (hτLs : τL ≤ s)
      (hss' : s < s') (hs'τR : s' ≤ τR) (hτR : τR ≤ β)
      (hfree : ∀ r ∈ Ioo τL τR, P r ∉ closure K.N)
      {x y : Space d} (hx : x ∈ left) (hy : y ∈ right) (hxH : x ∈ K.H) (hyH : y ∈ K.H)
      (hPs : P s ∈ K.H) (hPs' : P s' ∈ K.H)
      (haccx : K.E.internal K.H (⟨P s, hPs⟩, ⟨x, hxH⟩) < ENNReal.ofReal K.η)
      (haccy : K.E.internal K.H (⟨P s', hPs'⟩, ⟨y, hyH⟩) < ENNReal.ofReal K.η),
      K.CutAcc P s c εT := by
    intro c left right hcT hleftT hrightT hmono α β s s' τL τR hα hβ hτL hτLs hss' hs'τR hτR
      hfree x y hx hy hxH hyH hPs hPs' haccx haccy
    have hsI : Icc s s' ⊆ Icc a t := Icc_subset_Icc (hα.trans (hτL.trans hτLs))
      (hs'τR.trans (hτR.trans hβ))
    have hD := s20_isCurve_of_admissible K.D hadm K.hlam (ha0.trans (hα.trans (hτL.trans hτLs)))
      hss'.le ((hs'τR.trans (hτR.trans hβ)).trans ht1) (hmidU.mono_left hsI)
      (fun r _ => K.hw_lo _)
    have hE := s20_isCurve_of_comparison K.E K.D K.hEC hD
    have hlen : K.E.len P s s' ≤ ENNReal.ofReal ((K.C : ℝ) * (T₀ * K.lam / K.a₀)) :=
      (curveLength_mono _ hτLs hs'τR).trans (hexcD τL τR (hα.trans hτL)
        (hτLs.trans_lt (hss'.trans_le hs'τR)) (hτR.trans hβ) hfree)
    have hxU := K.H_sub_U hxH
    have hyU := K.H_sub_U hyH
    have hPsU := K.H_sub_U hPs
    have hPs'U := K.H_sub_U hPs'
    have hint : K.E.internal K.U (⟨x, hxU⟩, ⟨y, hyU⟩) < ENNReal.ofReal ζ := by
      have e1 : K.E.internal K.U (⟨x, hxU⟩, ⟨P s, hPsU⟩) < ENNReal.ofReal K.η := by
        rw [K.E.internal_comm]
        exact (K.E.internal_anti K.H_sub_U ⟨P s, hPs⟩ ⟨x, hxH⟩).trans_lt haccx
      have e2 : K.E.internal K.U (⟨P s, hPsU⟩, ⟨P s', hPs'U⟩) ≤
          ENNReal.ofReal ((K.C : ℝ) * (T₀ * K.lam / K.a₀)) :=
        (K.E.internal_le_len K.U hE (hmidU.mono_left hsI)).trans hlen
      have e3 : K.E.internal K.U (⟨P s', hPs'U⟩, ⟨y, hyU⟩) < ENNReal.ofReal K.η :=
        (K.E.internal_anti K.H_sub_U ⟨P s', hPs'⟩ ⟨y, hyH⟩).trans_lt haccy
      calc K.E.internal K.U (⟨x, hxU⟩, ⟨y, hyU⟩)
          ≤ K.E.internal K.U (⟨x, hxU⟩, ⟨P s, hPsU⟩) +
            K.E.internal K.U (⟨P s, hPsU⟩, ⟨y, hyU⟩) := K.E.internal_triangle _ _ _ _
        _ ≤ K.E.internal K.U (⟨x, hxU⟩, ⟨P s, hPsU⟩) +
            (K.E.internal K.U (⟨P s, hPsU⟩, ⟨P s', hPs'U⟩) +
              K.E.internal K.U (⟨P s', hPs'U⟩, ⟨y, hyU⟩)) :=
            add_le_add le_rfl (K.E.internal_triangle _ _ _ _)
        _ < ENNReal.ofReal K.η + (ENNReal.ofReal ((K.C : ℝ) * (T₀ * K.lam / K.a₀)) +
              ENNReal.ofReal K.η) := by
            apply ENNReal.add_lt_add e1
            exact ENNReal.add_lt_add_of_le_of_lt
              (ne_top_of_le_ne_top ENNReal.ofReal_ne_top e2) e2 e3
        _ = ENNReal.ofReal (2 * K.η + (K.C : ℝ) * (T₀ * K.lam / K.a₀)) := by
            rw [← ENNReal.ofReal_add hXnn hη, ← ENNReal.ofReal_add hη (add_nonneg hXnn hη)]
            congr 1
            ring
        _ < ENNReal.ofReal ζ := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
            (add_nonneg (by linarith) hXnn) hmod)).mpr hmod
    have hdT : MT.dT x y < εT := hζ x y hxU hyU (hleftT hx) (hrightT hy) hint
    exact K.cutAcc_of_anchor MT hη (hleftT hx) hcT hPs hxH haccx (MT.dT_nonneg _ _)
      ((hmono x hx y hy).trans_lt hdT)
  by_cases hmark : ∃ i, k₁ ∈ MT.Lu i ∧ k₂ ∈ MT.Rv i
  · exfalso
    obtain ⟨i, hk₁L, hk₂R⟩ := hmark
    apply hact
    -- SV-20.19: the contact near `v`
    obtain ⟨sv, hsv, hsvacc, hPsv_close, hPsv_δ⟩ : ∃ sv ∈ Icc a t,
        K.CutAcc P sv (MT.v i) (εN + εT) ∧ dist (P sv) (MT.v i) < δsm + δbig ∧
        dist (P sv) (MT.v i) ≤ (Fu i).δ := by
      by_cases hnear : k₂ ∈ obox (MT.v i) (Fv i).θ
      · have hb := hboxv i k₂ hnear
        have htri := dist_triangle (P t) k₂ (MT.v i)
        exact ⟨t, ⟨hat, le_rfl⟩, K.cutAcc_mono (K.cutAcc_of_anchor MT hη hk₂T (MT.v_mem i) hPtH
          hk₂H hacc₂ (MT.dT_nonneg _ _) (hnear_v i k₂ hk₂T hnear)) (by linarith),
          by linarith [hb.1], by linarith [hb.2]⟩
      · have hPaFL : P a ∈ (Fv i).FL := (Fv i).farL k₁ (MT.Lu_sub_Lv i hk₁L)
          (fun h => disjoint_left.mp (hLu_v i) hk₁L h) (P a) (hPa_close.le.trans (hδv i))
        have hPtFR : P t ∈ (Fv i).FR := (Fv i).farR k₂ hk₂R hnear (P t)
          (hPt_close.le.trans (hδv i))
        obtain ⟨s, hs, hPs, hcase⟩ := K.cut_contact (gv i) (Fv i).FL_closed (Fv i).FR_closed
          (Fv i).FL_out (Fv i).sepFF (Fv i).sepNF (Fv i).sepFN hP hadm ha0 hat ht1 hmidU hmass
          hBcap (fun s s' h1 h2 h3 h4 => (hexc s s' h1 h2 h3 h4).trans_le (hδv i)) hPaFL hPtFR
        have hfin : ∀ s, s ∈ Icc a t → K.CutAcc P s (MT.v i) εT →
            ∃ sv ∈ Icc a t, K.CutAcc P sv (MT.v i) (εN + εT) ∧
              dist (P sv) (MT.v i) < δsm + δbig ∧ dist (P sv) (MT.v i) ≤ (Fu i).δ := by
          intro s hs hacc
          have hcl := hclose hs (MT.v_mem i) hacc.2.2
          have hbig : 0 ≤ δbig := hδbig
          exact ⟨s, hs, K.cutAcc_mono hacc (by linarith), by linarith, hcl.le.trans (hδu i)⟩
        rcases hcase with ⟨hcH, hacc⟩ | ⟨x, hx, y, hy, hxH, hyH, haccx, s', hs', hss', hPs',
            haccy, τL, τR, hτL, hτLs, hs'τR, hτR, hfree⟩
        · exact hfin s hs (K.cutAcc_of_direct hη hεT hPs hcH hacc)
        · exact hfin s hs (hexc_acc (MT.v_mem i) (MT.Lv_sub_T i) (MT.Rv_sub_T i)
            (MT.cut_mono_v i) le_rfl le_rfl hτL hτLs hss' hs'τR hτR hfree hx hy hxH hyH hPs hPs'
            haccx haccy)
    -- SV-20.19: an earlier contact near `u`
    obtain ⟨su, hsu, hsuacc, hPsu_close⟩ : ∃ su ∈ Icc a sv,
        K.CutAcc P su (MT.u i) (εN + εT) ∧ dist (P su) (MT.u i) < δsm + δbig := by
      by_cases hnear : k₁ ∈ obox (MT.u i) (Fu i).θ
      · have hb := hboxu i k₁ hnear
        have htri := dist_triangle (P a) k₁ (MT.u i)
        exact ⟨a, ⟨le_rfl, hsv.1⟩, K.cutAcc_mono (K.cutAcc_of_anchor MT hη hk₁T (MT.u_mem i) hPaH
          hk₁H hacc₁ (MT.dT_nonneg _ _) (hnear_u i k₁ hk₁T hnear)) (by linarith), by linarith⟩
      · have hPaFL : P a ∈ (Fu i).FL := (Fu i).farL k₁ hk₁L hnear (P a)
          (hPa_close.le.trans (hδu i))
        have hPsvFR : P sv ∈ (Fu i).FR := (Fu i).farR (MT.v i) (MT.v_in_Ru i) (hv_u i) (P sv)
          hPsv_δ
        obtain ⟨s, hs, hPs, hcase⟩ := K.cut_contact (gu i) (Fu i).FL_closed (Fu i).FR_closed
          (Fu i).FL_out (Fu i).sepFF (Fu i).sepNF (Fu i).sepFN hP hadm ha0 hsv.1
          (hsv.2.trans ht1) (hmidU.mono_left (Icc_subset_Icc le_rfl hsv.2))
          (hmassle a sv le_rfl hsv.2) hBcap
          (fun s s' h1 h2 h3 h4 => (hexc s s' h1 h2 (h3.trans hsv.2) h4).trans_le (hδu i))
          hPaFL hPsvFR
        have hfin : ∀ s, s ∈ Icc a sv → K.CutAcc P s (MT.u i) εT →
            ∃ su ∈ Icc a sv, K.CutAcc P su (MT.u i) (εN + εT) ∧
              dist (P su) (MT.u i) < δsm + δbig := by
          intro s hs hacc
          have hcl := hclose ⟨hs.1, hs.2.trans hsv.2⟩ (MT.u_mem i) hacc.2.2
          have hbig : 0 ≤ δbig := hδbig
          exact ⟨s, hs, K.cutAcc_mono hacc (by linarith), by linarith⟩
        rcases hcase with ⟨hcH, hacc⟩ | ⟨x, hx, y, hy, hxH, hyH, haccx, s', hs', hss', hPs',
            haccy, τL, τR, hτL, hτLs, hs'τR, hτR, hfree⟩
        · exact hfin s hs (K.cutAcc_of_direct hη hεT hPs hcH hacc)
        · exact hfin s hs (hexc_acc (MT.u_mem i) (MT.Lu_sub_T i) (MT.Ru_sub_T i)
            (MT.cut_mono_u i) le_rfl hsv.2 hτL hτLs hss' hs'τR hτR hfree hx hy hxH hyH hPs hPs'
            haccx haccy)
    have hsuI : su ∈ Icc a t := ⟨hsu.1, hsu.2.trans hsv.2⟩
    have hsusv : su < sv := by
      rcases eq_or_lt_of_le hsu.2 with h | h
      · exfalso
        rw [h] at hPsu_close
        have htri := dist_triangle (MT.u i) (P sv) (MT.v i)
        rw [dist_comm (MT.u i) (P sv)] at htri
        linarith [huv i]
      · exact h
    -- the global mark test and the chronological mass
    have hDlow := hDlsc i (P su) (P sv) hPsu_close hPsv_close
    have hJU : MapsTo P (Icc su sv) K.U := hmidU.mono_left (Icc_subset_Icc hsu.1 hsv.2)
    have hlenJ := s20_len_le_of_admissible K.D hadm (ha0.trans hsu.1) hsusv.le
      (hsv.2.trans ht1) hJU (fun r _ => K.hw_lo _)
    have hlam0 : ENNReal.ofReal K.lam ≠ 0 := (ENNReal.ofReal_pos.mpr K.hlam).ne'
    have hmassJ : ENNReal.ofReal (K.lam * MT.aR i) < μ (Icc su sv) := by
      rw [ENNReal.ofReal_mul K.hlam.le]
      calc ENNReal.ofReal K.lam * ENNReal.ofReal (MT.aR i)
          < ENNReal.ofReal K.lam * K.D (P su, P sv) :=
            ENNReal.mul_lt_mul_right hlam0 ENNReal.ofReal_ne_top hDlow
        _ ≤ ENNReal.ofReal K.lam * K.D.len P su sv := mul_le_mul_right (K.D.le_len P hsusv.le) _
        _ ≤ μ (Icc su sv) := hlenJ
    have haR := MT.aR_pos i
    have hlama : 0 < K.lam * MT.aR i := mul_pos K.hlam haR
    -- the shortcut through the protected middle
    have hcost : K.E.weightedDistOn K.w (s20W d) (P su, P sv) <
        ENNReal.ofReal cA * μ (Icc su sv) := by
      have hroute := K.route_weighted MT (MT.u_mem i) (MT.v_mem i)
      have hsym : K.E.weightedDistOn K.w (s20W d) (MT.v i, P sv) =
          K.E.weightedDistOn K.w (s20W d) (P sv, MT.v i) :=
        HigherDimLQGMetric.weylDistOn_comm _ _
      have hdT := MT.mark_len i
      have hdT0 := MT.dT_nonneg (MT.u i) (MT.v i)
      have hA1 : 0 ≤ K.η + K.lam * (εN + εT) :=
        add_nonneg hη (mul_nonneg K.hlam.le (add_nonneg hεN hεT))
      calc K.E.weightedDistOn K.w (s20W d) (P su, P sv)
          ≤ K.E.weightedDistOn K.w (s20W d) (P su, MT.u i) +
            K.E.weightedDistOn K.w (s20W d) (MT.u i, P sv) :=
            HigherDimLQGMetric.weylDistOn_triangle (w := K.w ∘ K.E.val) (S := K.E.pt '' _) _ _ _
        _ ≤ K.E.weightedDistOn K.w (s20W d) (P su, MT.u i) +
            (K.E.weightedDistOn K.w (s20W d) (MT.u i, MT.v i) +
              K.E.weightedDistOn K.w (s20W d) (MT.v i, P sv)) :=
            add_le_add le_rfl (HigherDimLQGMetric.weylDistOn_triangle (w := K.w ∘ K.E.val)
              (S := K.E.pt '' _) _ _ _)
        _ ≤ ENNReal.ofReal (K.η + K.lam * (εN + εT)) +
            (ENNReal.ofReal (K.lam * MT.dT (MT.u i) (MT.v i)) +
              ENNReal.ofReal (K.η + K.lam * (εN + εT))) :=
            add_le_add hsuacc.2.1 (add_le_add hroute (hsym ▸ hsvacc.2.1))
        _ = ENNReal.ofReal (2 * (K.η + K.lam * (εN + εT)) + K.lam * MT.dT (MT.u i) (MT.v i)) := by
            rw [← ENNReal.ofReal_add (mul_nonneg K.hlam.le hdT0) hA1,
              ← ENNReal.ofReal_add hA1 (add_nonneg (mul_nonneg K.hlam.le hdT0) hA1)]
            congr 1
            ring
        _ < ENNReal.ofReal (cA * (K.lam * MT.aR i)) := by
            rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hcA hlama)]
            have := hratio i
            nlinarith [K.hlam]
        _ = ENNReal.ofReal cA * ENNReal.ofReal (K.lam * MT.aR i) := ENNReal.ofReal_mul hcA.le
        _ ≤ ENNReal.ofReal cA * μ (Icc su sv) := mul_le_mul_right hmassJ.le _
    have hbJ : ENNReal.ofReal b < μ (Icc su sv) :=
      ((ENNReal.ofReal_lt_ofReal_iff hlama).mpr (hbmark i)).trans hmassJ
    exact ⟨su, sv, ha0.trans hsu.1, hsusv, hsv.2.trans ht1, hJU ⟨le_rfl, hsusv.le⟩,
      hJU ⟨hsusv.le, le_rfl⟩, hbJ, hcost, su, sv, le_rfl, hsusv.le, le_rfl,
      fun r hr => hmidW ⟨hsu.1.trans hr.1, hr.2.trans hsv.2⟩, hbJ⟩
  · -- SV-20.20: no full mark on the anchor route, so (13.35) restores originally
    push Not at hmark
    have hk₁U := MT.T_sub_U hk₁T
    have hk₂U := MT.T_sub_U hk₂T
    have hEU := MT.unmarked k₁ k₂ hk₁U hk₂U hk₁T hk₂T (fun i h => hmark i h.1 h.2)
    have hδtree : 0 < δtree := by
      by_contra hneg
      push Not at hneg
      rw [ENNReal.ofReal_of_nonpos hneg] at hEU
      exact absurd hEU (not_lt.mpr bot_le)
    have hPaW := K.H_sub_W hPaH
    have hPtW := K.H_sub_W hPtH
    have hk₁W := hUW hk₁U
    have hk₂W := hUW hk₂U
    have e1 : K.E.internal (s20W d) (⟨P a, hPaW⟩, ⟨k₁, hk₁W⟩) < ENNReal.ofReal K.η :=
      (K.E.internal_anti K.H_sub_W ⟨P a, hPaH⟩ ⟨k₁, hk₁H⟩).trans_lt hacc₁
    have e2 : K.E.internal (s20W d) (⟨k₁, hk₁W⟩, ⟨k₂, hk₂W⟩) < ENNReal.ofReal δtree :=
      (K.E.internal_anti hUW ⟨k₁, hk₁U⟩ ⟨k₂, hk₂U⟩).trans_lt hEU
    have e3 : K.E.internal (s20W d) (⟨k₂, hk₂W⟩, ⟨P t, hPtW⟩) < ENNReal.ofReal K.η := by
      rw [K.E.internal_comm]
      exact (K.E.internal_anti K.H_sub_W ⟨P t, hPtH⟩ ⟨k₂, hk₂H⟩).trans_lt hacc₂
    have hεpos : 0 < ε := by linarith
    have hbound : K.E.internal (s20W d) (⟨P a, hPaW⟩, ⟨P t, hPtW⟩) < ENNReal.ofReal ε := by
      calc K.E.internal (s20W d) (⟨P a, hPaW⟩, ⟨P t, hPtW⟩)
          ≤ K.E.internal (s20W d) (⟨P a, hPaW⟩, ⟨k₁, hk₁W⟩) +
            K.E.internal (s20W d) (⟨k₁, hk₁W⟩, ⟨P t, hPtW⟩) := K.E.internal_triangle _ _ _ _
        _ ≤ K.E.internal (s20W d) (⟨P a, hPaW⟩, ⟨k₁, hk₁W⟩) +
            (K.E.internal (s20W d) (⟨k₁, hk₁W⟩, ⟨k₂, hk₂W⟩) +
              K.E.internal (s20W d) (⟨k₂, hk₂W⟩, ⟨P t, hPtW⟩)) :=
            add_le_add le_rfl (K.E.internal_triangle _ _ _ _)
        _ < ENNReal.ofReal K.η + (ENNReal.ofReal δtree + ENNReal.ofReal K.η) :=
            ENNReal.add_lt_add e1 (ENNReal.add_lt_add e2 e3)
        _ = ENNReal.ofReal (2 * K.η + δtree) := by
            rw [← ENNReal.ofReal_add hδtree.le hη, ← ENNReal.ofReal_add hη (by positivity)]
            congr 1
            ring
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hrestore.le
    rcases eq_or_lt_of_le hat with heq | hlt
    · -- a degenerate middle: extend the second contact slightly
      have ha1 : a < 1 := lt_of_le_of_ne (hat.trans ht1) (fun h => hP1 (h ▸ hPaW))
      obtain ⟨a', haa', ha'1, hPaW', hPa'W, hPa'U, hsmall⟩ :=
        K.extend_contact hP hadm ⟨ha0, hat.trans ht1⟩ ha1 hρa hεpos hUW
      refine ⟨a, a', ha0, haa', ha'1, K.H_sub_U hPaH, hPa'U, hPaW', hPa'W, fun s hs hfs =>
        ⟨(hbr s hs hfs).1, ((hbr s hs hfs).2.trans heq.symm.le).trans haa'.le⟩, hsmall⟩
    · exact ⟨a, t, ha0, hlt, ht1, K.H_sub_U hPaH, K.H_sub_U hPtH, hPaW, hPtW, hbr, hbound⟩

end S20BracketData

#print axioms S20BracketData.fixed_depth_contract

end PositiveQMetric

namespace PositiveQMetric

/-- The provisional threshold of SV-20.17 at depth `λ`. -/
def s20Threshold (a₀ agap acoll aout T₀ amin lam : ℝ) : ℝ :=
  (1 / 4) * min (min (min 1 (a₀ * agap)) (min (a₀ * acoll) (a₀ * aout)))
    (min (T₀ * lam) (lam * amin))

/-- SV-20.20, numerical part: along `λ_n → 0⁺` with `η_n = λ_n²`, all "large depth"
requirements of SV-20.17–SV-20.20 eventually hold, with threshold `s20Threshold`. The
fixed choices (`η₀`, `T₀`, `ε_T`, `δtree`) precede the depth. -/
theorem s20_eventually_depth {lam : ℕ → ℝ} (hlam0 : ∀ n, 0 < lam n)
    (hlim : Tendsto lam atTop (𝓝 0))
    {C a₀ η₀ LT cA c₀ T₀ agap acoll aout ain bar εT εR ζ ε δtree amin : ℝ}
    (hC : 0 ≤ C) (ha₀ : 0 < a₀) (hT₀ : 0 < T₀) (hagap : 0 < agap) (hacoll : 0 < acoll)
    (haout : 0 < aout) (hain : 0 < ain) (hamin : 0 < amin) (hζ : 0 < ζ) (hεT : 0 ≤ εT)
    (hcore0 : 2 * η₀ < cA * (a₀ * agap)) (hlong0 : LT < cA * T₀)
    (hbar0 : εT < bar) (hratio0 : 2 * εR < (cA - c₀) * amin) (hrest0 : δtree < ε) :
    ∀ᶠ n in atTop,
      0 < s20Threshold a₀ agap acoll aout T₀ amin (lam n) ∧
      2 * s20Threshold a₀ agap acoll aout T₀ amin (lam n) ≤ 1 ∧
      s20Threshold a₀ agap acoll aout T₀ amin (lam n) < a₀ * agap ∧
      s20Threshold a₀ agap acoll aout T₀ amin (lam n) < a₀ * acoll ∧
      s20Threshold a₀ agap acoll aout T₀ amin (lam n) < a₀ * aout ∧
      s20Threshold a₀ agap acoll aout T₀ amin (lam n) < T₀ * lam n ∧
      (∀ aR, amin ≤ aR → s20Threshold a₀ agap acoll aout T₀ amin (lam n) < lam n * aR) ∧
      2 * η₀ + 2 * lam n ^ 2 + lam n * LT < cA * (a₀ * agap) ∧
      2 * lam n ^ 2 + lam n * LT < cA * (T₀ * lam n) ∧
      T₀ * lam n < a₀ * ain ∧ T₀ * lam n < a₀ * aout ∧
      C * (T₀ * lam n / a₀) < bar ∧ lam n ^ 2 + εT < bar ∧
      2 * lam n ^ 2 + C * (T₀ * lam n / a₀) < ζ ∧
      (∀ aR, amin ≤ aR → c₀ ≤ cA →
        2 * (lam n ^ 2 + lam n * εR) + lam n * (c₀ * aR) ≤ cA * (lam n * aR)) ∧
      2 * lam n ^ 2 + δtree < ε := by
  have hbar : 0 < bar := lt_of_le_of_lt hεT hbar0
  have hev : ∀ (f : ℝ → ℝ) (R : ℝ), Continuous f → f 0 < R →
      ∀ᶠ n in atTop, f (lam n) < R := fun f R hf h0 =>
    ((hf.tendsto 0).comp hlim).eventually (gt_mem_nhds h0)
  have e1 := hev (fun x => 2 * η₀ + 2 * x ^ 2 + x * LT) _ (by fun_prop) (by simpa using hcore0)
  have e2 := hev (fun x => 2 * x + LT) _ (by fun_prop) (by simpa using hlong0)
  have e3 := hev (fun x => T₀ * x) (a₀ * ain) (by fun_prop) (by simp; positivity)
  have e4 := hev (fun x => T₀ * x) (a₀ * aout) (by fun_prop) (by simp; positivity)
  have e5 := hev (fun x => C * (T₀ * x / a₀)) bar (by fun_prop) (by simpa using hbar)
  have e6 := hev (fun x => x ^ 2 + εT) bar (by fun_prop) (by simpa using hbar0)
  have e7 := hev (fun x => 2 * x ^ 2 + C * (T₀ * x / a₀)) ζ (by fun_prop) (by simpa using hζ)
  have e8 := hev (fun x => 2 * x + 2 * εR) ((cA - c₀) * amin) (by fun_prop)
    (by simpa using hratio0)
  have e9 := hev (fun x => 2 * x ^ 2 + δtree) ε (by fun_prop) (by simpa using hrest0)
  have e10 := hev (fun x => x) 1 continuous_id (by norm_num)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  try simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hl := hlam0 n
  set b := s20Threshold a₀ agap acoll aout T₀ amin (lam n) with hb
  set m := min (min (min 1 (a₀ * agap)) (min (a₀ * acoll) (a₀ * aout)))
    (min (T₀ * lam n) (lam n * amin)) with hm
  have hbm : b = (1 / 4) * m := rfl
  have hm1 : m ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmg : m ≤ a₀ * agap := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmc : m ≤ a₀ * acoll := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmo : m ≤ a₀ * aout := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmT : m ≤ T₀ * lam n := (min_le_right _ _).trans (min_le_left _ _)
  have hma : m ≤ lam n * amin := (min_le_right _ _).trans (min_le_right _ _)
  have hmpos : 0 < m := by
    simp only [hm, lt_min_iff]
    refine ⟨⟨⟨one_pos, by positivity⟩, by positivity, by positivity⟩, by positivity,
      by positivity⟩
  refine ⟨by rw [hbm]; positivity, by rw [hbm]; linarith, by rw [hbm]; linarith,
    by rw [hbm]; linarith, by rw [hbm]; linarith, by rw [hbm]; linarith, ?_, h1, ?_, h3, h4,
    h5, h6, h7, ?_, h9⟩
  · intro aR haR
    rw [hbm]
    have : lam n * amin ≤ lam n * aR := mul_le_mul_of_nonneg_left haR hl.le
    linarith
  · have := mul_lt_mul_of_pos_left h2 hl
    nlinarith
  · intro aR haR hc
    have hcc : (cA - c₀) * amin ≤ (cA - c₀) * aR := mul_le_mul_of_nonneg_left haR (by linarith)
    have : 2 * lam n + 2 * εR + c₀ * aR ≤ cA * aR := by nlinarith
    have := mul_le_mul_of_nonneg_left this hl.le
    nlinarith

#print axioms s20_eventually_depth

end PositiveQMetric

namespace PositiveQMetric

/-- SV-20.20: for some sufficiently large **fixed** depth `n`, every admissible
chronological path at that depth without charged activity at ratio `c_A` and threshold
`b_n` has original canonical restoration with budget `ε` (= `ε₀/2`). The depth family
`K n` shares the metrics, buffer and tree, has `λ_n → 0⁺`, `η_n = λ_n²`, gate caps above
`C·A/λ_n` and `C·T₀`, and all other constants fixed; the fixed cut neighbourhoods precede
the depth, and the depth gates are given at every depth. -/
theorem exists_depth_uniform_restoration {d : ℕ} (K : ℕ → S20BracketData d)
    {E D : ExtMetric (Space d)} {U T : Set (Space d)}
    (hKE : ∀ n, (K n).E = E) (hKD : ∀ n, (K n).D = D) (hKU : ∀ n, (K n).U = U)
    (hKT : ∀ n, (K n).T = T)
    {c₀ δtree : ℝ} (MT : S20MarkedTree E D U T c₀ δtree)
    (Fu : ∀ i, S20CutFixed (MT.u i) (MT.Lu i) (MT.Ru i))
    (Fv : ∀ i, S20CutFixed (MT.v i) (MT.Lv i) (MT.Rv i))
    (gu : ∀ n i, S20CutGate (K n).E (MT.u i) (MT.Lu i) (MT.Ru i)
      (closure (K n).N) (K n).H (Fu i).NL (Fu i).NR (K n).B (K n).η (Fu i).θ)
    (gv : ∀ n i, S20CutGate (K n).E (MT.v i) (MT.Lv i) (MT.Rv i)
      (closure (K n).N) (K n).H (Fv i).NL (Fv i).NR (K n).B (K n).η (Fv i).θ)
    {lam : ℕ → ℝ} (hlam0 : ∀ n, 0 < lam n) (hlim : Tendsto lam atTop (𝓝 0))
    {C A a₀ η₀ LT csh cA T₀ agap acoll aout ain ε amin εN εT δsm δbig bar ζ M : ℝ}
    (hKlam : ∀ n, (K n).lam = lam n) (hKη : ∀ n, (K n).η = lam n ^ 2)
    (hKC : ∀ n, ((K n).C : ℝ) = C) (hKA : ∀ n, (K n).A = A) (hKa₀ : ∀ n, (K n).a₀ = a₀)
    (hKη₀ : ∀ n, (K n).η₀ = η₀) (hKLT : ∀ n, (K n).LT = LT) (hKcsh : ∀ n, (K n).csh = csh)
    (hKagap : ∀ n, (K n).agap = agap) (hKacoll : ∀ n, (K n).acoll = acoll)
    (hKaout : ∀ n, (K n).aout = aout) (hKain : ∀ n, (K n).ain = ain) (hKM : ∀ n, (K n).M = M)
    (hKB : ∀ n, C * (A / lam n) ≤ (K n).B ∧ C * T₀ ≤ (K n).B)
    (hM : C * (A / a₀) ≤ M) (hη₀ : 0 ≤ η₀) (hLT : 0 ≤ LT) (hcA : 0 < cA) (hcsh : csh ≤ cA)
    (hT₀ : 0 < T₀) (hagap : 0 < agap) (hacoll : 0 < acoll) (haout : 0 < aout)
    (hain : 0 < ain) (hamin : 0 < amin) (hεN : 0 ≤ εN) (hεT : 0 ≤ εT) (hζ : 0 < ζ)
    (hδsm : 0 < δsm) (hδbig : 0 ≤ δbig) (hc₀ : c₀ ≤ cA)
    (hcore0 : 2 * η₀ < cA * (a₀ * agap)) (hlong0 : LT < cA * T₀)
    (hbar0 : εT < bar) (hratio0 : 2 * (εN + εT) < (cA - c₀) * amin) (hrest0 : δtree < ε)
    (haR : ∀ i, amin ≤ MT.aR i)
    (hUW : U ⊆ s20W d)
    (hbar : ∀ x y, x ∈ U → y ∈ U → E (x, y) < ENNReal.ofReal bar → dist x y < δsm)
    (hζK : ∀ x y (hx : x ∈ U) (hy : y ∈ U), x ∈ T → y ∈ T →
      E.internal U (⟨x, hx⟩, ⟨y, hy⟩) < ENNReal.ofReal ζ → MT.dT x y < εT)
    (hDlsc : ∀ i x y, dist x (MT.u i) < δsm + δbig → dist y (MT.v i) < δsm + δbig →
      ENNReal.ofReal (MT.aR i) < D (x, y))
    (hδu : ∀ i, δsm ≤ (Fu i).δ) (hδv : ∀ i, δsm ≤ (Fv i).δ)
    (huv : ∀ i, 2 * (δsm + δbig) ≤ dist (MT.u i) (MT.v i))
    (hLu_v : ∀ i, Disjoint (MT.Lu i) (obox (MT.v i) (Fv i).θ))
    (hv_u : ∀ i, MT.v i ∉ obox (MT.u i) (Fu i).θ)
    (hnear_u : ∀ i, ∀ x ∈ T, x ∈ obox (MT.u i) (Fu i).θ → MT.dT x (MT.u i) < εN)
    (hnear_v : ∀ i, ∀ x ∈ T, x ∈ obox (MT.v i) (Fv i).θ → MT.dT x (MT.v i) < εN)
    (hboxu : ∀ i x, x ∈ obox (MT.u i) (Fu i).θ → dist x (MT.u i) < δbig)
    (hboxv : ∀ i x, x ∈ obox (MT.v i) (Fv i).θ →
      dist x (MT.v i) < δbig ∧ δsm + dist x (MT.v i) ≤ (Fu i).δ) :
    ∃ n, S20.LocalChronologicalContract (K n).E (K n).D (K n).w (K n).f (K n).U (s20W d) cA
      (s20Threshold a₀ agap acoll aout T₀ amin (lam n)) ε := by
  have hC : 0 ≤ C := by rw [← hKC 0]; exact (K 0).C.coe_nonneg
  have ha₀ : 0 < a₀ := by rw [← hKa₀ 0]; exact (K 0).ha₀
  obtain ⟨n, hb0, h2b, hbgap, hbcoll, hbout, hbT, hbmark, hcore, hlong, hin, hout, hexcb,
      haccb, hmod, hratio, hrest⟩ :=
    (s20_eventually_depth (εR := εN + εT) hlam0 hlim hC ha₀ hT₀ hagap hacoll haout hain hamin
      hζ hεT hcore0 hlong0 hbar0 hratio0 hrest0).exists
  refine ⟨n, (K n).fixed_depth_contract (T₀ := T₀) (hKE n) (hKD n) (hKU n) (hKT n) MT Fu Fv
    (gu n) (gv n) hδsm hδbig hεN hεT hUW hbar hζK hDlsc hδu hδv huv hLu_v hv_u hnear_u
    hnear_v hboxu hboxv ?_ ?_ ?_ ?_ ?_ hcA ?_ hb0 h2b ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_⟩
  all_goals simp only [hKlam, hKη, hKC, hKA, hKa₀, hKη₀, hKLT, hKcsh, hKagap, hKacoll, hKaout,
    hKain, hKM]
  · exact hM
  · exact (hKB n).1
  · exact hη₀
  · positivity
  · exact hLT
  · exact hcsh
  · exact hbgap
  · exact hbcoll
  · exact hbout
  · exact hbT
  · exact hcore
  · exact hlong
  · exact hin
  · exact hout
  · rw [mul_div_assoc, div_self (hlam0 n).ne', mul_one]; exact (hKB n).2
  · exact hexcb
  · exact haccb
  · exact hmod
  · exact fun i => hratio _ (haR i) hc₀
  · exact fun i => hbmark _ (haR i)
  · exact hrest

#print axioms exists_depth_uniform_restoration


end PositiveQMetric
