import PositiveQMetric.S20.ContractBasics
import PositiveQMetric.S20.Baseline

/-!
# Selected bracketing contacts and the core/long alternatives

SV-20.17 (with the charged form required by SV-20.21), proof of Proposition 13.42,
paper p. 93, text lines 4895–4905.

One sample and one discount depth are fixed. The data are the outputs of the earlier
steps: the depth-independent span cap and lower crossing bounds (SV-20.15), the finite
attachment menu (SV-20.14), the entry germ gates (SV-20.11), the protected tree with its
route budget `L_T` (SV-20.10) and the literal weight (SV-20.16). All regions are
sup-norm shells: `W = {r < 4}`, the collector `{r ≤ ρc}`, the tree region
`{t₁ < r < t₂}` containing `G ∪ cl N`, the closed attachment subband `{r₀ ≤ r ≤ r₁}`,
the baseline carrier `G ⊆ {r ≤ g₁}`, the collector strip `{ρc ≤ r ≤ ρe}` and the outer
exit strip `{e₁ ≤ r ≤ e₂}`.

Main result `s20_inactive_has_short_germ_middle`: if an admissible chronological path
has no charged active interval at ratio `c_A` and threshold `b`, then both selected
contacts are germ contacts, they bracket every positive-support visit, and the
intervening mass is at most `T₀ λ`. The core alternative and a long germ middle each
produce a charged active interval (charges: the untouched gap crossing, the whole middle,
or the untouched exit strip crossing).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The sup-norm radius. -/
def s20Rad {d : ℕ} (x : Space d) : ℝ := ‖WithLp.ofLp x‖

theorem continuous_s20Rad (d : ℕ) : Continuous (s20Rad (d := d)) :=
  (PiLp.continuous_ofLp _ _).norm

/-- The working region `W = B₄`. -/
def s20W (d : ℕ) : Set (Space d) := {x | s20Rad x < 4}

theorem s20_rad_cont_on {d : ℕ} {P : ℝ → Space d} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) :
    ContinuousOn (fun t => s20Rad (P t)) (Icc a b) :=
  (continuous_s20Rad d).comp_continuousOn hP

/-- `E ≤ C D` controls lengths. -/
theorem s20_len_le_of_comparison {X : Type*} (E D : ExtMetric X) {C : ℝ≥0}
    (hEC : ∀ x y, E (x, y) ≤ C * D (x, y)) (P : ℝ → X) (a b : ℝ) :
    E.len P a b ≤ C * D.len P a b := by
  have hL : LipschitzOnWith C (fun z : D.Space => E.pt (D.val z)) univ :=
    fun x _ y _ => hEC _ _
  exact LipschitzOnWith.comp_eVariationOn_le hL (mapsTo_univ _ _)

/-- `E ≤ C D` transfers metric continuity. -/
theorem s20_isCurve_of_comparison {X : Type*} (E D : ExtMetric X) {C : ℝ≥0}
    (hEC : ∀ x y, E (x, y) ≤ C * D (x, y)) {P : ℝ → X} {a b : ℝ} (hP : D.IsCurve P a b) :
    E.IsCurve P a b := by
  have hL : LipschitzWith C (fun z : D.Space => E.pt (D.val z)) := fun x y => hEC _ _
  exact ⟨hP.1, hL.continuous.comp_continuousOn hP.2⟩

/-- The fixed local data at one sample and one depth. -/
structure S20BracketData (d : ℕ) where
  E : ExtMetric (Space d)
  D : ExtMetric (Space d)
  C : ℝ≥0
  hEC : ∀ x y, E (x, y) ≤ C * D (x, y)
  /-- annular path buffer, weight, support function -/
  U : Set (Space d)
  w : Space d → ℝ
  f : Space d → ℝ
  /-- tree, tube, gate access region, chart buffers, attachment band, baseline carrier -/
  T : Set (Space d)
  N : Set (Space d)
  H : Set (Space d)
  Buf : Set (Space d)
  band : Set (Space d)
  G : Set (Space d)
  menu : Set (Space d)
  shells : Set (Space d)
  ends : Set (Space d)
  /-- radii -/
  t₁ : ℝ
  t₂ : ℝ
  ρc : ℝ
  ρe : ℝ
  e₁ : ℝ
  e₂ : ℝ
  r₀ : ℝ
  r₁ : ℝ
  g₁ : ℝ
  /-- inner exit strip `{i₁ ≤ r ≤ i₂}` -/
  i₁ : ℝ
  i₂ : ℝ
  /-- constants -/
  lam : ℝ
  a₀ : ℝ
  agap : ℝ
  acoll : ℝ
  aout : ℝ
  ain : ℝ
  A : ℝ
  M : ℝ
  B : ℝ
  η₀ : ℝ
  η : ℝ
  LT : ℝ
  csh : ℝ
  -- geometry
  hG : IsClosed G
  hZ : G ∪ closure N ⊆ {x | t₁ < s20Rad x ∧ s20Rad x < t₂}
  hBuf : Buf ⊆ {x | t₁ < s20Rad x ∧ s20Rad x < t₂}
  hH : H ⊆ {x | t₁ < s20Rad x ∧ s20Rad x < t₂}
  hbandU : band ⊆ U
  hendsU : ends ⊆ U
  hT : T ⊆ {x | s20Rad x < 4}
  hband : ∀ x, r₀ ≤ s20Rad x → s20Rad x ≤ r₁ → x ∈ band
  hbandW : band ⊆ {x | s20Rad x < 4}
  hGr : G ⊆ {x | s20Rad x ≤ g₁}
  hU : ∀ x, i₁ ≤ s20Rad x → s20Rad x ≤ e₂ → x ∈ U
  hends : ends ⊆ {x | ρe ≤ s20Rad x}
  hr : t₁ ≤ g₁ ∧ g₁ < r₀ ∧ r₀ < r₁ ∧ r₁ ≤ ρc ∧ t₂ ≤ ρc ∧ ρc < ρe ∧ ρe ≤ e₂ ∧ t₂ ≤ e₁ ∧
    e₁ < e₂ ∧ e₂ < 4
  ht₁₂ : t₁ < t₂
  hi : i₁ < i₂ ∧ i₂ ≤ t₁
  -- weight
  hlam : 0 < lam
  ha₀ : 0 < a₀
  hw_lo : ∀ x, lam ≤ w x
  hw_hi : ∀ x, w x ≤ 1
  hwT : ∀ x ∈ T, w x ≤ lam
  hw_off : ∀ x ∉ closure N, a₀ ≤ w x
  hw_sh : ∀ x ∈ shells, w x = 1
  hshU : shells ⊆ U
  hf : ∀ x, 0 < f x → x ∈ G ∪ closure N
  -- crossings (SV-20.15)
  hgap : ∀ x y, s20Rad x = r₀ → s20Rad y = g₁ → ENNReal.ofReal agap ≤ D (x, y)
  hcoll : ∀ x y, s20Rad x = ρe → s20Rad y = ρc → ENNReal.ofReal acoll ≤ D (x, y)
  hout : ∀ x y, s20Rad x = e₁ → s20Rad y = e₂ → ENNReal.ofReal aout ≤ D (x, y)
  hin : ∀ x y, s20Rad x = i₂ → s20Rad y = i₁ → ENNReal.ofReal ain ≤ D (x, y)
  -- the depth-independent span cap (SV-20.15)
  hspan : ∀ (P : ℝ → Space d) (μ : Measure ℝ),
      ContinuousOn P (Icc (0 : ℝ) 1) → IsFiniteMeasure μ → NullSingletonClass μ →
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) shells →
        D.len P a b ≤ μ (Icc a b)) →
      ∀ b ∈ Ioc (0 : ℝ) 1,
        (¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ ends ∧ P t ∈ ends ∧
            (∃ u ∈ Icc a t, P u ∈ {x | s20Rad x ≤ ρc}) ∧
            ∃ ha : P a ∈ s20W d, ∃ ht : P t ∈ s20W d,
            ENNReal.ofReal b ≤ μ (Icc a t) ∧
            E.internal (s20W d) (⟨P a, ha⟩, ⟨P t, ht⟩) <
              ENNReal.ofReal csh * μ (Icc a t)) →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ {x | s20Rad x ≤ ρc} →
          P t ∈ {x | s20Rad x ≤ ρc} → μ (Icc s t) ≤ ENNReal.ofReal A
  -- the menu (SV-20.14)
  hmenuT : menu ⊆ T
  hmenu : ∀ (Q : ℝ → Space d) (a b : ℝ), E.IsCurve Q a b → MapsTo Q (Icc a b) band →
      E.len Q a b ≤ ENNReal.ofReal M →
      (∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s20Rad (Q s) = r₀ ∧ s20Rad (Q t) = r₁) →
      ∃ u ∈ Icc a b, ∃ q ∈ menu, ∃ hu : Q u ∈ band, ∃ hq : q ∈ band,
        E.internal band (⟨Q u, hu⟩, ⟨q, hq⟩) < ENNReal.ofReal η₀
  -- the entry gates (SV-20.11)
  hgate : ∀ (Q : ℝ → Space d) (a e : ℝ), E.IsCurve Q a e → ContinuousOn Q (Icc a e) →
      E.len Q a e ≤ ENNReal.ofReal B → Q a ∉ Buf → Q e ∈ closure N →
      ∃ k ∈ T, ∃ t ∈ Icc a e, ∃ hQt : Q t ∈ H, ∃ hk : k ∈ H,
        E.internal H (⟨Q t, hQt⟩, ⟨k, hk⟩) < ENNReal.ofReal η
  -- tree routes (SV-20.10)
  hroutes : S16CarrierRoutes E T (ENNReal.ofReal LT)

namespace S20BracketData

variable {d : ℕ} (K : S20BracketData d)


/-- The collector. -/
def col : Set (Space d) := {x | s20Rad x ≤ K.ρc}

/-- The contact target `G ∪ cl N`. -/
def Z : Set (Space d) := K.G ∪ closure K.N

theorem isClosed_Z : IsClosed K.Z := K.hG.union isClosed_closure

theorem hU' (x : Space d) (h₁ : K.t₁ ≤ s20Rad x) (h₂ : s20Rad x ≤ K.e₂) : x ∈ K.U :=
  K.hU x ((K.hi.1.le.trans K.hi.2).trans h₁) h₂


/-- Exit gate, by reversing the entry gate. -/
theorem exit_gate (Q : ℝ → Space d) (a e : ℝ) (hQ : K.E.IsCurve Q a e)
    (hc : ContinuousOn Q (Icc a e)) (hlen : K.E.len Q a e ≤ ENNReal.ofReal K.B)
    (ha : Q a ∈ closure K.N) (he : Q e ∉ K.Buf) :
    ∃ k ∈ K.T, ∃ t ∈ Icc a e, ∃ hQt : Q t ∈ K.H, ∃ hk : k ∈ K.H,
      K.E.internal K.H (⟨Q t, hQt⟩, ⟨k, hk⟩) < ENNReal.ofReal K.η := by
  let R : ℝ → Space d := fun t => Q (a + e - t)
  have hmaps : MapsTo (fun t : ℝ => a + e - t) (Icc a e) (Icc a e) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hφ : ContinuousOn (fun t : ℝ => a + e - t) (Icc a e) :=
    (continuousOn_const.sub continuousOn_id)
  have hR : K.E.IsCurve R a e := ⟨hQ.1, hQ.2.comp hφ hmaps⟩
  have hRc : ContinuousOn R (Icc a e) := hc.comp hφ hmaps
  have hRlen : K.E.len R a e = K.E.len Q a e := K.E.len_reverse Q hQ.1
  obtain ⟨k, hk, t, ht, hRt, hkH, hacc⟩ := K.hgate R a e hR hRc (hRlen ▸ hlen)
    (by simpa [R] using he) (by simpa [R] using ha)
  exact ⟨k, hk, a + e - t, hmaps ht, hRt, hkH, hacc⟩

/-- A selected left or right contact: germ (access `< η` to a tree anchor through `H`)
or core (access `< η₀` to a menu point through the band, with an untouched gap
crossing of mass at least `a₀·agap` on the tree side of the contact). -/
def GermContact (P : ℝ → Space d) (s : ℝ) : Prop :=
  ∃ k ∈ K.T, ∃ hs : P s ∈ K.H, ∃ hk : k ∈ K.H,
    K.E.internal K.H (⟨P s, hs⟩, ⟨k, hk⟩) < ENNReal.ofReal K.η

def CoreContact (P : ℝ → Space d) (s : ℝ) : Prop :=
  ∃ q ∈ K.menu, ∃ hs : P s ∈ K.band, ∃ hq : q ∈ K.band,
    K.E.internal K.band (⟨P s, hs⟩, ⟨q, hq⟩) < ENNReal.ofReal K.η₀

end S20BracketData

#print axioms s20_len_le_of_comparison
#print axioms s20_isCurve_of_comparison
#print axioms S20BracketData.exit_gate

/-- From `ofReal m * L ≤ μv ≤ ofReal A` get `L ≤ ofReal (A/m)`. -/
theorem s20_len_bound {L μv : ℝ≥0∞} {m A : ℝ} (hm : 0 < m) (h1 : ENNReal.ofReal m * L ≤ μv)
    (h2 : μv ≤ ENNReal.ofReal A) : L ≤ ENNReal.ofReal (A / m) := by
  rw [ENNReal.ofReal_div_of_pos hm, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hm).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h1.trans h2

theorem s20_coe_mul_ofReal (C : ℝ≥0) (x : ℝ) :
    (C : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal ((C : ℝ) * x) := by
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]

namespace S20BracketData

variable {d : ℕ} (K : S20BracketData d)

/-- The tested thin-shell shortcuts are charged: absence of charged activity at ratio
`c_A ≥ c_sh` and threshold `b` gives the premise of the span cap at threshold `2b`
(SV-20.21: "the thin-shell shortcuts tested by the span-cap recurrence all have the
collector crossing"). -/
theorem spanCap_premise {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ) {cA b : ℝ} (hcsh : K.csh ≤ cA)
    (hb : 0 < b) (hbcoll : b < K.a₀ * K.acoll)
    (hno : ¬ S20.LocalActiveWithOwnCharge K.E K.w K.U (s20W d) cA b P μ) :
    ¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ K.ends ∧ P t ∈ K.ends ∧
        (∃ u ∈ Icc a t, P u ∈ {x | s20Rad x ≤ K.ρc}) ∧
        ∃ ha : P a ∈ s20W d, ∃ ht : P t ∈ s20W d,
        ENNReal.ofReal (2 * b) ≤ μ (Icc a t) ∧
        K.E.internal (s20W d) (⟨P a, ha⟩, ⟨P t, ht⟩) <
          ENNReal.ofReal K.csh * μ (Icc a t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  rintro ⟨a, t, ha0, hat, ht1, hae, hte, ⟨u, hu, hPu⟩, haW, htW, hmass, hshort⟩
  apply hno
  have hra : K.ρe ≤ s20Rad (P a) := K.hends hae
  obtain ⟨α, β, hα, hαβ, hβ, hrα, hrβ, hbetween⟩ := s20_down_crossing hu.1
    (s20_rad_cont_on (hP.mono (Icc_subset_Icc ha0 (hu.2.trans ht1)))) h6 hra hPu
  have hZr := K.hZ
  have havoid : ∀ s ∈ Icc α β, P s ∉ closure K.N := fun s hs hN => by
    have := (hZr (Or.inr hN)).2
    linarith [(hbetween s hs).1]
  have hmapsU : MapsTo P (Icc α β) K.U := fun s hs =>
    K.hU' _ (by linarith [(hbetween s hs).1]) (by linarith [(hbetween s hs).2])
  have hmapsW : MapsTo P (Icc α β) (s20W d) := fun s hs => by
    show s20Rad (P s) < 4
    linarith [(hbetween s hs).2]
  have hlen := s20_len_le_of_admissible K.D hadm (ha0.trans hα) hαβ.le
    (hβ.trans (hu.2.trans ht1)) hmapsU (fun s hs => K.hw_off _ (havoid s hs))
  have hcross := K.hcoll (P α) (P β) hrα hrβ
  have hmc : ENNReal.ofReal (K.a₀ * K.acoll) ≤ μ (Icc α β) := by
    rw [ENNReal.ofReal_mul K.ha₀.le]
    exact (mul_le_mul_right (hcross.trans (K.D.le_len P hαβ.le)) _).trans hlen
  refine ⟨a, t, ha0, hat, ht1, K.hendsU hae, K.hendsU hte, ?_, ?_, α, β, hα, hαβ.le,
    hβ.trans hu.2, hmapsW, ?_⟩
  · exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hmass
  · calc K.E.weightedDistOn K.w (s20W d) (P a, P t)
        ≤ K.E.internal (s20W d) (⟨P a, haW⟩, ⟨P t, htW⟩) :=
          s20_weighted_access_le K.E (subset_refl (s20W d)) K.hw_hi ⟨P a, haW⟩ ⟨P t, htW⟩
      _ < ENNReal.ofReal K.csh * μ (Icc a t) := hshort
      _ ≤ ENNReal.ofReal cA * μ (Icc a t) := mul_le_mul_left (ENNReal.ofReal_le_ofReal hcsh) _
  · exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by nlinarith [K.ha₀])).mpr hbcoll) hmc

/-- Selection of the left contact (reading the path from its start to its first
contact with `G ∪ cl N`). -/
theorem left_contact {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ) (hP0 : P 0 ∉ (s20W d))
    (hspanP : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ K.col → P t ∈ K.col →
      μ (Icc s t) ≤ ENNReal.ofReal K.A)
    (hM : (K.C : ℝ) * (K.A / K.a₀) ≤ K.M) (hB : (K.C : ℝ) * (K.A / K.lam) ≤ K.B)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hPτ : P τ ∈ K.Z)
    (hbefore : ∀ t ∈ Ico 0 τ, P t ∉ K.Z) :
    (∃ s ∈ Icc 0 τ, K.GermContact P s) ∨
    (∃ s ∈ Icc 0 τ, K.CoreContact P s ∧ ∃ γ₁ γ₂ : ℝ, s ≤ γ₁ ∧ γ₁ ≤ γ₂ ∧ γ₂ ≤ τ ∧
      MapsTo P (Icc γ₁ γ₂) (s20W d) ∧ ENNReal.ofReal (K.a₀ * K.agap) ≤ μ (Icc γ₁ γ₂)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  have hr0 : 4 ≤ s20Rad (P 0) := not_lt.mp hP0
  have hPτ' := K.hZ hPτ
  have hPc : ContinuousOn P (Icc 0 τ) := hP.mono (Icc_subset_Icc le_rfl hτ.2)
  by_cases hN : P τ ∈ closure K.N
  · left
    have hTRc : IsClosed {x : Space d | s20Rad x ≤ K.t₁ ∨ K.t₂ ≤ s20Rad x} :=
      (isClosed_le (continuous_s20Rad d) continuous_const).union
        (isClosed_le continuous_const (continuous_s20Rad d))
    obtain ⟨σ, hσ, hPσ, hafter⟩ := s20_last_time hPc hTRc
      ⟨0, ⟨le_rfl, hτ.1⟩, Or.inr (by linarith)⟩
    have hστ : σ < τ := by
      rcases eq_or_lt_of_le hσ.2 with h | h
      · subst h
        rcases hPσ with h' | h' <;> linarith [hPτ'.1, hPτ'.2]
      · exact h
    have hin : ∀ t ∈ Ioc σ τ, K.t₁ < s20Rad (P t) ∧ s20Rad (P t) < K.t₂ := fun t ht => by
      have := hafter t ht
      simp only [mem_ofPred_eq, not_or, not_le] at this
      exact this
    have hσr : K.t₁ ≤ s20Rad (P σ) ∧ s20Rad (P σ) ≤ K.t₂ := by
      have hc : ContinuousWithinAt (fun t => s20Rad (P t)) (Ioc σ τ) σ :=
        ((s20_rad_cont_on hPc) σ hσ).mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hσ.1 le_rfl))
      have hne : (𝓝[Ioc σ τ] σ).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hστ.ne]
        exact ⟨le_rfl, hστ.le⟩
      exact ⟨ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht => (hin t ht).1.le),
        le_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht => (hin t ht).2.le)⟩
    have hrarm : ∀ t ∈ Icc σ τ, K.t₁ ≤ s20Rad (P t) ∧ s20Rad (P t) ≤ K.t₂ := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]; exact hσr
      · exact ⟨(hin t ⟨h, ht.2⟩).1.le, (hin t ⟨h, ht.2⟩).2.le⟩
    have harmU : MapsTo P (Icc σ τ) K.U := fun t ht =>
      K.hU' _ (hrarm t ht).1 (by linarith [(hrarm t ht).2])
    have hD : K.D.IsCurve P σ τ := s20_isCurve_of_admissible K.D hadm K.hlam hσ.1 hστ.le hτ.2
      harmU (fun t _ => K.hw_lo _)
    have hE := s20_isCurve_of_comparison K.E K.D K.hEC hD
    have hmass := hspanP σ τ hσ.1 hστ.le hτ.2
      (show s20Rad (P σ) ≤ K.ρc by linarith [hσr.2])
      (show s20Rad (P τ) ≤ K.ρc by linarith [hPτ'.2])
    have hlenD := s20_len_bound K.hlam (s20_len_le_of_admissible K.D hadm hσ.1 hστ.le hτ.2
      harmU (fun t _ => K.hw_lo _)) hmass
    have hlenE : K.E.len P σ τ ≤ ENNReal.ofReal K.B :=
      (s20_len_le_of_comparison K.E K.D K.hEC P σ τ).trans
        ((mul_le_mul_right hlenD _).trans (by
          rw [s20_coe_mul_ofReal]; exact ENNReal.ofReal_le_ofReal hB))
    have hσBuf : P σ ∉ K.Buf := fun h => by
      have := K.hBuf h
      rcases hPσ with h' | h' <;> linarith [this.1, this.2]
    obtain ⟨k, hk, s, hs, hPs, hkH, hacc⟩ := K.hgate P σ τ hE (hPc.mono
      (Icc_subset_Icc hσ.1 le_rfl)) hlenE hσBuf hN
    exact ⟨s, ⟨hσ.1.trans hs.1, hs.2⟩, k, hk, hPs, hkH, hacc⟩
  · right
    have hG : P τ ∈ K.G := hPτ.resolve_right hN
    have hrτ : s20Rad (P τ) ≤ K.g₁ := K.hGr hG
    obtain ⟨α, β, hα, hαβ, hβ, hrα, hrβ, hbet⟩ := s20_down_crossing hτ.1 (s20_rad_cont_on hPc)
      h3 (by linarith) (by linarith)
    have hβτ : β < τ := lt_of_le_of_ne hβ (fun h => by rw [h] at hrβ; linarith)
    have havoid : ∀ t ∈ Icc α β, P t ∉ closure K.N := fun t ht hN' =>
      hbefore t ⟨hα.trans ht.1, lt_of_le_of_lt ht.2 hβτ⟩ (Or.inr hN')
    have harmU : MapsTo P (Icc α β) K.U := fun t ht =>
      K.hU' _ (by linarith [(hbet t ht).1]) (by linarith [(hbet t ht).2])
    have harmband : MapsTo P (Icc α β) K.band := fun t ht =>
      K.hband _ (hbet t ht).1 (hbet t ht).2
    have hD : K.D.IsCurve P α β := s20_isCurve_of_admissible K.D hadm K.ha₀ hα hαβ.le
      (hβ.trans hτ.2) harmU (fun t ht => K.hw_off _ (havoid t ht))
    have hE := s20_isCurve_of_comparison K.E K.D K.hEC hD
    have hmass := hspanP α β hα hαβ.le (hβ.trans hτ.2)
      (show s20Rad (P α) ≤ K.ρc by linarith) (show s20Rad (P β) ≤ K.ρc by linarith)
    have hlenD := s20_len_bound K.ha₀ (s20_len_le_of_admissible K.D hadm hα hαβ.le
      (hβ.trans hτ.2) harmU (fun t ht => K.hw_off _ (havoid t ht))) hmass
    have hlenE : K.E.len P α β ≤ ENNReal.ofReal K.M :=
      (s20_len_le_of_comparison K.E K.D K.hEC P α β).trans
        ((mul_le_mul_right hlenD _).trans (by
          rw [s20_coe_mul_ofReal]; exact ENNReal.ofReal_le_ofReal hM))
    obtain ⟨u, hu, q, hq, hPu, hqb, hacc⟩ := K.hmenu P α β hE harmband hlenE
      ⟨β, ⟨hαβ.le, le_rfl⟩, α, ⟨le_rfl, hαβ.le⟩, hrβ, hrα⟩
    obtain ⟨γ₁, γ₂, hγ₁, hγ₁₂, hγ₂, hrγ₁, hrγ₂, hgbet⟩ := s20_down_crossing hβτ.le
      (s20_rad_cont_on (hPc.mono (Icc_subset_Icc (hα.trans hαβ.le) le_rfl))) h2
      (le_of_eq hrβ.symm) hrτ
    have hgavoid : ∀ t ∈ Icc γ₁ γ₂, P t ∉ closure K.N := fun t ht hN' => by
      rcases lt_or_eq_of_le (ht.2.trans hγ₂) with h | h
      · exact hbefore t ⟨hα.trans (hαβ.le.trans (hγ₁.trans ht.1)), h⟩ (Or.inr hN')
      · exact hN (h ▸ hN')
    have hgU : MapsTo P (Icc γ₁ γ₂) K.U := fun t ht =>
      K.hU' _ (by linarith [(hgbet t ht).1]) (by linarith [(hgbet t ht).2])
    have hgW : MapsTo P (Icc γ₁ γ₂) (s20W d) := fun t ht => by
      show s20Rad (P t) < 4
      linarith [(hgbet t ht).2]
    have hglen := s20_len_le_of_admissible K.D hadm (hα.trans (hαβ.le.trans hγ₁)) hγ₁₂.le
      (hγ₂.trans hτ.2) hgU (fun t ht => K.hw_off _ (hgavoid t ht))
    have hgmass : ENNReal.ofReal (K.a₀ * K.agap) ≤ μ (Icc γ₁ γ₂) := by
      rw [ENNReal.ofReal_mul K.ha₀.le]
      exact (mul_le_mul_right ((K.hgap _ _ hrγ₁ hrγ₂).trans (K.D.le_len P hγ₁₂.le)) _).trans hglen
    exact ⟨u, ⟨hα.trans hu.1, hu.2.trans hβ⟩, ⟨q, hq, hPu, hqb, hacc⟩, γ₁, γ₂,
      hu.2.trans hγ₁, hγ₁₂.le, hγ₂, hgW, hgmass⟩

end S20BracketData

#print axioms S20BracketData.spanCap_premise
#print axioms S20BracketData.left_contact

namespace S20BracketData

variable {d : ℕ} (K : S20BracketData d)

/-- Selection of the right contact (reading the path backwards from its end to its last
contact with `G ∪ cl N`). -/
theorem right_contact {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ) (hP1 : P 1 ∉ s20W d)
    (hspanP : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ K.col → P t ∈ K.col →
      μ (Icc s t) ≤ ENNReal.ofReal K.A)
    (hM : (K.C : ℝ) * (K.A / K.a₀) ≤ K.M) (hB : (K.C : ℝ) * (K.A / K.lam) ≤ K.B)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hPτ : P τ ∈ K.Z)
    (hafter : ∀ t ∈ Ioc τ 1, P t ∉ K.Z) :
    (∃ s ∈ Icc τ 1, K.GermContact P s) ∨
    (∃ s ∈ Icc τ 1, K.CoreContact P s ∧ ∃ γ₁ γ₂ : ℝ, τ ≤ γ₁ ∧ γ₁ ≤ γ₂ ∧ γ₂ ≤ s ∧
      MapsTo P (Icc γ₁ γ₂) (s20W d) ∧ ENNReal.ofReal (K.a₀ * K.agap) ≤ μ (Icc γ₁ γ₂)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  have hr1 : 4 ≤ s20Rad (P 1) := not_lt.mp hP1
  have hPτ' := K.hZ hPτ
  have hPc : ContinuousOn P (Icc τ 1) := hP.mono (Icc_subset_Icc hτ.1 le_rfl)
  by_cases hN : P τ ∈ closure K.N
  · left
    have hTRc : IsClosed {x : Space d | s20Rad x ≤ K.t₁ ∨ K.t₂ ≤ s20Rad x} :=
      (isClosed_le (continuous_s20Rad d) continuous_const).union
        (isClosed_le continuous_const (continuous_s20Rad d))
    obtain ⟨σ, hσ, hPσ, hbefore⟩ := s20_first_time hPc hTRc
      ⟨1, ⟨hτ.2, le_rfl⟩, Or.inr (by linarith)⟩
    have hτσ : τ < σ := by
      rcases eq_or_lt_of_le hσ.1 with h | h
      · subst h
        rcases hPσ with h' | h' <;> linarith [hPτ'.1, hPτ'.2]
      · exact h
    have hin : ∀ t ∈ Ico τ σ, K.t₁ < s20Rad (P t) ∧ s20Rad (P t) < K.t₂ := fun t ht => by
      have := hbefore t ht
      simp only [mem_ofPred_eq, not_or, not_le] at this
      exact this
    have hσr : K.t₁ ≤ s20Rad (P σ) ∧ s20Rad (P σ) ≤ K.t₂ := by
      have hc : ContinuousWithinAt (fun t => s20Rad (P t)) (Ico τ σ) σ :=
        ((s20_rad_cont_on hPc) σ hσ).mono (Ico_subset_Icc_self.trans
          (Icc_subset_Icc le_rfl hσ.2))
      have hne : (𝓝[Ico τ σ] σ).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hτσ.ne]
        exact ⟨hτσ.le, le_rfl⟩
      exact ⟨ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht => (hin t ht).1.le),
        le_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht => (hin t ht).2.le)⟩
    have hrarm : ∀ t ∈ Icc τ σ, K.t₁ ≤ s20Rad (P t) ∧ s20Rad (P t) ≤ K.t₂ := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h]; exact hσr
      · exact ⟨(hin t ⟨ht.1, h⟩).1.le, (hin t ⟨ht.1, h⟩).2.le⟩
    have harmU : MapsTo P (Icc τ σ) K.U := fun t ht =>
      K.hU' _ (hrarm t ht).1 (by linarith [(hrarm t ht).2])
    have hD : K.D.IsCurve P τ σ := s20_isCurve_of_admissible K.D hadm K.hlam hτ.1 hτσ.le hσ.2
      harmU (fun t _ => K.hw_lo _)
    have hE := s20_isCurve_of_comparison K.E K.D K.hEC hD
    have hmass := hspanP τ σ hτ.1 hτσ.le hσ.2
      (show s20Rad (P τ) ≤ K.ρc by linarith [hPτ'.2])
      (show s20Rad (P σ) ≤ K.ρc by linarith [hσr.2])
    have hlenD := s20_len_bound K.hlam (s20_len_le_of_admissible K.D hadm hτ.1 hτσ.le hσ.2
      harmU (fun t _ => K.hw_lo _)) hmass
    have hlenE : K.E.len P τ σ ≤ ENNReal.ofReal K.B :=
      (s20_len_le_of_comparison K.E K.D K.hEC P τ σ).trans
        ((mul_le_mul_right hlenD _).trans (by
          rw [s20_coe_mul_ofReal]; exact ENNReal.ofReal_le_ofReal hB))
    have hσBuf : P σ ∉ K.Buf := fun h => by
      have := K.hBuf h
      rcases hPσ with h' | h' <;> linarith [this.1, this.2]
    obtain ⟨k, hk, s, hs, hPs, hkH, hacc⟩ := K.exit_gate P τ σ hE (hPc.mono
      (Icc_subset_Icc le_rfl hσ.2)) hlenE hN hσBuf
    exact ⟨s, ⟨hs.1, hs.2.trans hσ.2⟩, k, hk, hPs, hkH, hacc⟩
  · right
    have hG : P τ ∈ K.G := hPτ.resolve_right hN
    have hrτ : s20Rad (P τ) ≤ K.g₁ := K.hGr hG
    obtain ⟨α, β, hα, hαβ, hβ, hrα, hrβ, hbet⟩ := s20_up_crossing hτ.2 (s20_rad_cont_on hPc)
      h3 (by linarith) (by linarith)
    have hτα : τ < α := lt_of_le_of_ne hα (fun h => by rw [← h] at hrα; linarith)
    have havoid : ∀ t ∈ Icc α β, P t ∉ closure K.N := fun t ht hN' =>
      hafter t ⟨lt_of_lt_of_le hτα ht.1, ht.2.trans hβ⟩ (Or.inr hN')
    have harmU : MapsTo P (Icc α β) K.U := fun t ht =>
      K.hU' _ (by linarith [(hbet t ht).1]) (by linarith [(hbet t ht).2])
    have harmband : MapsTo P (Icc α β) K.band := fun t ht =>
      K.hband _ (hbet t ht).1 (hbet t ht).2
    have hα0 : 0 ≤ α := hτ.1.trans hα
    have hD : K.D.IsCurve P α β := s20_isCurve_of_admissible K.D hadm K.ha₀ hα0 hαβ.le
      hβ harmU (fun t ht => K.hw_off _ (havoid t ht))
    have hE := s20_isCurve_of_comparison K.E K.D K.hEC hD
    have hmass := hspanP α β hα0 hαβ.le hβ
      (show s20Rad (P α) ≤ K.ρc by linarith) (show s20Rad (P β) ≤ K.ρc by linarith)
    have hlenD := s20_len_bound K.ha₀ (s20_len_le_of_admissible K.D hadm hα0 hαβ.le
      hβ harmU (fun t ht => K.hw_off _ (havoid t ht))) hmass
    have hlenE : K.E.len P α β ≤ ENNReal.ofReal K.M :=
      (s20_len_le_of_comparison K.E K.D K.hEC P α β).trans
        ((mul_le_mul_right hlenD _).trans (by
          rw [s20_coe_mul_ofReal]; exact ENNReal.ofReal_le_ofReal hM))
    obtain ⟨u, hu, q, hq, hPu, hqb, hacc⟩ := K.hmenu P α β hE harmband hlenE
      ⟨α, ⟨le_rfl, hαβ.le⟩, β, ⟨hαβ.le, le_rfl⟩, hrα, hrβ⟩
    obtain ⟨γ₁, γ₂, hγ₁, hγ₁₂, hγ₂, hrγ₁, hrγ₂, hgbet⟩ := s20_up_crossing hτα.le
      (s20_rad_cont_on (hPc.mono (Icc_subset_Icc le_rfl (hαβ.le.trans hβ)))) h2 hrτ
      (le_of_eq hrα.symm)
    have hgavoid : ∀ t ∈ Icc γ₁ γ₂, P t ∉ closure K.N := fun t ht hN' => by
      rcases eq_or_lt_of_le (hγ₁.trans ht.1) with h | h
      · exact hN (h ▸ hN')
      · exact hafter t ⟨h, ht.2.trans (hγ₂.trans (hαβ.le.trans hβ))⟩ (Or.inr hN')
    have hgU : MapsTo P (Icc γ₁ γ₂) K.U := fun t ht =>
      K.hU' _ (by linarith [(hgbet t ht).1]) (by linarith [(hgbet t ht).2])
    have hgW : MapsTo P (Icc γ₁ γ₂) (s20W d) := fun t ht => by
      show s20Rad (P t) < 4
      linarith [(hgbet t ht).2]
    have hglen := s20_len_le_of_admissible K.D hadm (hτ.1.trans hγ₁) hγ₁₂.le
      (hγ₂.trans (hαβ.le.trans hβ)) hgU (fun t ht => K.hw_off _ (hgavoid t ht))
    have hgmass : ENNReal.ofReal (K.a₀ * K.agap) ≤ μ (Icc γ₁ γ₂) := by
      rw [ENNReal.ofReal_mul K.ha₀.le]
      refine (mul_le_mul_right ?_ _).trans hglen
      exact (K.hgap _ _ hrγ₂ hrγ₁).trans ((K.D.comm _ _).le.trans (K.D.le_len P hγ₁₂.le))
    exact ⟨u, ⟨hα.trans hu.1, hu.2.trans hβ⟩, ⟨q, hq, hPu, hqb, hacc⟩, γ₁, γ₂,
      hγ₁, hγ₁₂.le, hγ₂.trans hu.1, hgW, hgmass⟩

end S20BracketData

#print axioms S20BracketData.right_contact

theorem s20_cost_arith {a c lam L : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (hL : 0 ≤ L) : ENNReal.ofReal a + ENNReal.ofReal lam * ENNReal.ofReal L +
      ENNReal.ofReal c = ENNReal.ofReal (a + lam * L + c) := by
  rw [← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_add ha (mul_nonneg hlam hL),
    ← ENNReal.ofReal_add (add_nonneg ha (mul_nonneg hlam hL)) hc]

theorem s20_active_ratio {cost m cA : ℝ} {μv : ℝ≥0∞} (hcA : 0 < cA) (hm0 : 0 < m)
    (hm : ENNReal.ofReal m ≤ μv) (hlt : cost < cA * m) :
    ENNReal.ofReal cost < ENNReal.ofReal cA * μv := by
  calc ENNReal.ofReal cost < ENNReal.ofReal (cA * m) :=
        (ENNReal.ofReal_lt_ofReal_iff (mul_pos hcA hm0)).mpr hlt
    _ = ENNReal.ofReal cA * ENNReal.ofReal m := ENNReal.ofReal_mul hcA.le
    _ ≤ ENNReal.ofReal cA * μv := mul_le_mul_right hm _

theorem s20_lt_of_mass_pos {μ : Measure ℝ} [NullSingletonClass μ] {a t m : ℝ} (hm : 0 < m)
    (hle : a ≤ t) (hmass : ENNReal.ofReal m ≤ μ (Icc a t)) : a < t := by
  rcases eq_or_lt_of_le hle with h | h
  · subst h
    rw [Icc_self, measure_singleton] at hmass
    exact absurd hmass (not_le.mpr (ENNReal.ofReal_pos.mpr hm))
  · exact h

namespace S20BracketData

variable {d : ℕ} (K : S20BracketData d)

theorem germ_mem_H {P : ℝ → Space d} {s : ℝ} (h : K.GermContact P s) : P s ∈ K.H := by
  obtain ⟨_, _, hs, _⟩ := h
  exact hs

theorem H_sub_W : K.H ⊆ s20W d := fun x hx => by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  show s20Rad x < 4
  linarith [(K.hH hx).2]

theorem H_sub_U : K.H ⊆ K.U := fun x hx => by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  exact K.hU' _ (K.hH hx).1.le (by linarith [(K.hH hx).2])

/-- Weighted cost through anchors and the tree, for two germ contacts. -/
theorem germ_cost {P : ℝ → Space d} {s t : ℝ} (hη : 0 ≤ K.η) (hLT : 0 ≤ K.LT)
    (hs : K.GermContact P s) (ht : K.GermContact P t) :
    K.E.weightedDistOn K.w (s20W d) (P s, P t) ≤
      ENNReal.ofReal (2 * K.η + K.lam * K.LT) := by
  obtain ⟨k₁, hk₁, hPs, hk₁H, hacc₁⟩ := hs
  obtain ⟨k₂, hk₂, hPt, hk₂H, hacc₂⟩ := ht
  have hacc₂' : K.E.internal K.H (⟨k₂, hk₂H⟩, ⟨P t, hPt⟩) ≤ ENNReal.ofReal K.η := by
    rw [K.E.internal_comm]; exact hacc₂.le
  have h := s20_weighted_access_tree_access K.E K.hT K.H_sub_W K.H_sub_W K.hw_hi K.hwT
    K.hroutes hk₁ hk₂ hPs hk₁H hPt hk₂H hacc₁.le hacc₂'
  rw [s20_cost_arith hη hη K.hlam.le hLT] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- A contact of either type has an anchor in `T` with access `< η₀ + η` through a
region inside `U ∩ W`. -/
def AnyContact (P : ℝ → Space d) (s : ℝ) : Prop :=
  ∃ R : Set (Space d), R ⊆ s20W d ∧ R ⊆ K.U ∧ ∃ k ∈ K.T, ∃ hs : P s ∈ R, ∃ hk : k ∈ R,
    K.E.internal R (⟨P s, hs⟩, ⟨k, hk⟩) < ENNReal.ofReal (K.η₀ + K.η)

theorem germ_any {P : ℝ → Space d} {s : ℝ} (hη₀ : 0 ≤ K.η₀) (h : K.GermContact P s) :
    K.AnyContact P s := by
  obtain ⟨k, hk, hPs, hkH, hacc⟩ := h
  exact ⟨K.H, K.H_sub_W, K.H_sub_U, k, hk, hPs, hkH,
    hacc.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩

theorem core_any {P : ℝ → Space d} {s : ℝ} (hη : 0 ≤ K.η) (h : K.CoreContact P s) :
    K.AnyContact P s := by
  obtain ⟨q, hq, hPs, hqb, hacc⟩ := h
  exact ⟨K.band, K.hbandW, K.hbandU, q, K.hmenuT hq, hPs, hqb,
    hacc.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩

theorem any_cost {P : ℝ → Space d} {s t : ℝ} (hη₀ : 0 ≤ K.η₀) (hη : 0 ≤ K.η) (hLT : 0 ≤ K.LT)
    (hs : K.AnyContact P s) (ht : K.AnyContact P t) :
    K.E.weightedDistOn K.w (s20W d) (P s, P t) ≤
      ENNReal.ofReal (2 * K.η₀ + 2 * K.η + K.lam * K.LT) := by
  obtain ⟨R₁, hR₁W, -, k₁, hk₁, hPs, hk₁R, hacc₁⟩ := hs
  obtain ⟨R₂, hR₂W, -, k₂, hk₂, hPt, hk₂R, hacc₂⟩ := ht
  have hacc₂' : K.E.internal R₂ (⟨k₂, hk₂R⟩, ⟨P t, hPt⟩) ≤ ENNReal.ofReal (K.η₀ + K.η) := by
    rw [K.E.internal_comm]; exact hacc₂.le
  have h := s20_weighted_access_tree_access K.E K.hT hR₁W hR₂W K.hw_hi K.hwT
    K.hroutes hk₁ hk₂ hPs hk₁R hPt hk₂R hacc₁.le hacc₂'
  rw [s20_cost_arith (by linarith) (by linarith) K.hlam.le hLT] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem any_mem_U {P : ℝ → Space d} {s : ℝ} (h : K.AnyContact P s) : P s ∈ K.U := by
  obtain ⟨R, -, hRU, -, -, hPs, -⟩ := h
  exact hRU hPs

/-- SV-20.17 (charged form, SV-20.21): absent a charged active interval with endpoints
in the dominated buffer, an admissible path with endpoints outside `W` visiting the
positive support has two ordered germ contacts bracketing all support visits, with
accesses `< η` to tree anchors and intervening mass at most `T₀ λ`. The constants
satisfy the "large depth" inequalities of the blueprint, stated explicitly. -/
theorem inactive_has_short_germ_middle
    (hM : (K.C : ℝ) * (K.A / K.a₀) ≤ K.M) (hB : (K.C : ℝ) * (K.A / K.lam) ≤ K.B)
    (hη₀ : 0 ≤ K.η₀) (hη : 0 ≤ K.η) (hLT : 0 ≤ K.LT)
    {cA b T₀ : ℝ} (hcA : 0 < cA) (hcsh : K.csh ≤ cA) (hb : 0 < b) (h2b : 2 * b ≤ 1)
    (hbgap : b < K.a₀ * K.agap) (hbcoll : b < K.a₀ * K.acoll) (hbout : b < K.a₀ * K.aout)
    (hbT : b < T₀ * K.lam)
    (hcore : 2 * K.η₀ + 2 * K.η + K.lam * K.LT < cA * (K.a₀ * K.agap))
    (hlong : 2 * K.η + K.lam * K.LT < cA * (T₀ * K.lam))
    {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ) (hP0 : P 0 ∉ s20W d)
    (hP1 : P 1 ∉ s20W d) (hvis : ∃ s ∈ Icc (0 : ℝ) 1, 0 < K.f (P s))
    (hno : ¬ S20.LocalActiveWithOwnCharge K.E K.w K.U (s20W d) cA b P μ) :
    ∃ a t : ℝ, 0 ≤ a ∧ a ≤ t ∧ t ≤ 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < K.f (P s) → s ∈ Icc a t) ∧
      K.GermContact P a ∧ K.GermContact P t ∧ μ (Icc a t) ≤ ENNReal.ofReal (T₀ * K.lam) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  have hadm' := hadm
  obtain ⟨hfin, hnull, -, -⟩ := hadm'
  have hshdom : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) K.shells →
      K.D.len P a b ≤ μ (Icc a b) := by
    intro a b ha hab hb hsh
    have := hadm.2.2.2 a b ha hab hb (hsh.mono_right K.hshU)
    rwa [s20_weightedLen_eq_const K.D K.w hab zero_le_one (fun t ht => K.hw_sh _ (hsh ht)),
      ENNReal.ofReal_one, one_mul] at this
  have hspanP := K.hspan P μ hP hfin hnull hshdom (2 * b) ⟨by linarith, h2b⟩
    (K.spanCap_premise hP hadm hcsh hb hbcoll hno)
  obtain ⟨s₀, hs₀, hfs₀⟩ := hvis
  have hZ0 : P s₀ ∈ K.Z := K.hf _ hfs₀
  obtain ⟨τm, hτm, hPτm, hbef⟩ := s20_first_time hP K.isClosed_Z ⟨s₀, hs₀, hZ0⟩
  obtain ⟨τp, hτp, hPτp, haft⟩ := s20_last_time hP K.isClosed_Z ⟨s₀, hs₀, hZ0⟩
  have hbracket : ∀ s ∈ Icc (0 : ℝ) 1, 0 < K.f (P s) → s ∈ Icc τm τp := by
    intro s hs hfs
    have hZs := K.hf _ hfs
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hbef s ⟨hs.1, not_le.mp h⟩ hZs
    · by_contra h
      exact haft s ⟨not_le.mp h, hs.2⟩ hZs
  have hτmp : τm ≤ τp := (hbracket s₀ hs₀ hfs₀).1.trans (hbracket s₀ hs₀ hfs₀).2
  have hL := K.left_contact hP hadm hP0 hspanP hM hB hτm hPτm hbef
  have hR := K.right_contact hP hadm hP1 hspanP hM hB hτp hPτp haft
  have hgap0 : 0 < K.a₀ * K.agap := hb.trans hbgap
  -- a core contact on either side yields a charged active interval
  rcases hL with ⟨s, hs, hsg⟩ | ⟨s, hs, hsc, γ₁, γ₂, hsγ, hγ, hγτ, hgW, hgm⟩
  · rcases hR with ⟨t, ht, htg⟩ | ⟨t, ht, htc, γ₁, γ₂, hτγ, hγ, hγt, hgW, hgm⟩
    · -- both germ: the middle is short
      refine ⟨s, t, hs.1, hs.2.trans (hτmp.trans ht.1), ht.2, fun u hu hfu =>
        ⟨hs.2.trans (hbracket u hu hfu).1, (hbracket u hu hfu).2.trans ht.1⟩, hsg, htg, ?_⟩
      by_contra hlarge
      push Not at hlarge
      apply hno
      have hT0 : 0 < T₀ * K.lam := hb.trans hbT
      have hst : s < t := s20_lt_of_mass_pos hT0 (hs.2.trans (hτmp.trans ht.1)) hlarge.le
      have hPsU : P s ∈ K.U := K.H_sub_U (K.germ_mem_H hsg)
      have hPtU : P t ∈ K.U := K.H_sub_U (K.germ_mem_H htg)
      refine ⟨s, t, hs.1, hst, ht.2, hPsU, hPtU,
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT0).mpr hbT) hlarge.le,
        (K.germ_cost hη hLT hsg htg).trans_lt
          (s20_active_ratio hcA hT0 hlarge.le hlong), ?_⟩
      by_cases hW : MapsTo P (Icc s t) (s20W d)
      · exact ⟨s, t, le_rfl, hst.le, le_rfl, hW,
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT0).mpr hbT) hlarge.le⟩
      · -- the middle leaves `W`: it crosses the untouched outer exit strip inside `W`
        simp only [MapsTo, not_forall] at hW
        obtain ⟨v, hv, hPv⟩ := hW
        have hrv : 4 ≤ s20Rad (P v) := not_lt.mp hPv
        have hrs : s20Rad (P s) ≤ K.e₁ := by linarith [(K.hH (K.germ_mem_H hsg)).2]
        obtain ⟨α, β, hα, hαβ, hβ, hrα, hrβ, hbet⟩ := s20_up_crossing hv.1
          (s20_rad_cont_on (hP.mono (Icc_subset_Icc hs.1 (hv.2.trans ht.2)))) h9 hrs
          (by linarith)
        have havoid : ∀ u ∈ Icc α β, P u ∉ closure K.N := fun u hu hN => by
          have := (K.hZ (Or.inr hN)).2
          linarith [(hbet u hu).1]
        have hU' : MapsTo P (Icc α β) K.U := fun u hu =>
          K.hU' _ (by linarith [(hbet u hu).1, K.ht₁₂]) (hbet u hu).2
        have hW' : MapsTo P (Icc α β) (s20W d) := fun u hu => by
          show s20Rad (P u) < 4
          linarith [(hbet u hu).2]
        have hlen := s20_len_le_of_admissible K.D hadm (hs.1.trans hα) hαβ.le
          (hβ.trans (hv.2.trans ht.2)) hU' (fun u hu => K.hw_off _ (havoid u hu))
        have hmo : ENNReal.ofReal (K.a₀ * K.aout) ≤ μ (Icc α β) := by
          rw [ENNReal.ofReal_mul K.ha₀.le]
          exact (mul_le_mul_right ((K.hout _ _ hrα hrβ).trans (K.D.le_len P hαβ.le)) _).trans
            hlen
        exact ⟨α, β, hα, hαβ.le, hβ.trans hv.2, hW',
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hb.trans hbout)).mpr hbout) hmo⟩
    · -- right core
      exfalso
      apply hno
      have hγlt : γ₁ < γ₂ := s20_lt_of_mass_pos hgap0 hγ hgm
      have hst : s < t := lt_of_le_of_lt (hs.2.trans (hτmp.trans hτγ)) (hγlt.trans_le hγt)
      have hmass : ENNReal.ofReal (K.a₀ * K.agap) ≤ μ (Icc s t) :=
        hgm.trans (measure_mono (Icc_subset_Icc (hs.2.trans (hτmp.trans hτγ)) hγt))
      have hsA := K.germ_any hη₀ hsg
      have htA := K.core_any hη htc
      refine ⟨s, t, hs.1, hst, ht.2, K.any_mem_U hsA, K.any_mem_U htA,
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hgap0).mpr hbgap) hmass,
        (K.any_cost hη₀ hη hLT hsA htA).trans_lt (s20_active_ratio hcA hgap0 hmass hcore),
        γ₁, γ₂, hs.2.trans (hτmp.trans hτγ), hγ, hγt, hgW,
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hgap0).mpr hbgap) hgm⟩
  · -- left core
    exfalso
    apply hno
    have hγlt : γ₁ < γ₂ := s20_lt_of_mass_pos hgap0 hγ hgm
    have hsA := K.core_any hη hsc
    obtain ⟨t, ht, htA⟩ : ∃ t ∈ Icc τp 1, K.AnyContact P t := by
      rcases hR with ⟨t, ht, htg⟩ | ⟨t, ht, htc, -⟩
      · exact ⟨t, ht, K.germ_any hη₀ htg⟩
      · exact ⟨t, ht, K.core_any hη htc⟩
    have hst : s < t := lt_of_le_of_lt hsγ (hγlt.trans_le (hγτ.trans (hτmp.trans ht.1)))
    have hmass : ENNReal.ofReal (K.a₀ * K.agap) ≤ μ (Icc s t) :=
      hgm.trans (measure_mono (Icc_subset_Icc hsγ (hγτ.trans (hτmp.trans ht.1))))
    refine ⟨s, t, hs.1, hst, ht.2, K.any_mem_U hsA, K.any_mem_U htA,
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hgap0).mpr hbgap) hmass,
      (K.any_cost hη₀ hη hLT hsA htA).trans_lt (s20_active_ratio hcA hgap0 hmass hcore),
      γ₁, γ₂, hsγ, hγ, hγτ.trans (hτmp.trans ht.1), hgW,
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hgap0).mpr hbgap) hgm⟩

end S20BracketData

#print axioms S20BracketData.inactive_has_short_germ_middle

end PositiveQMetric
