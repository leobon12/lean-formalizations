import PositiveQMetric.S20.FreshContacts
import PositiveQMetric.S20.DepthAssembly

/-!
# §20's deterministic chain with the span cap restricted to paths with endpoints outside `W`

The span cap `S20BracketData.hspan` / `S20FixedData.hspan` is false as typed: the constant path at
the origin (inside the collector, outside the ends) with any finite atomless mass larger than
`A` violates it (`S20ChainSpanCap.lean`). Its only use, `inactive_has_short_germ_middle`, has
the path's endpoints outside `W = s20W d`. This file repeats the bracketing structure, the
contacts, the restoration and the depth assembly verbatim with the span cap carrying the two
endpoint hypotheses `P 0 ∉ s20W d`, `P 1 ∉ s20W d`; the one use passes `hP0 hP1`.
Every other field and proof is unchanged (only the names carry the suffix `R`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- The fixed local data at one sample and one depth. -/
structure S20BracketDataR (d : ℕ) where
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
      ContinuousOn P (Icc (0 : ℝ) 1) → P 0 ∉ s20W d → P 1 ∉ s20W d →
      IsFiniteMeasure μ → NullSingletonClass μ →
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

namespace S20BracketDataR

variable {d : ℕ} (K : S20BracketDataR d)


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

end S20BracketDataR

namespace S20BracketDataR

variable {d : ℕ} (K : S20BracketDataR d)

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

end S20BracketDataR

namespace S20BracketDataR

variable {d : ℕ} (K : S20BracketDataR d)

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

end S20BracketDataR

namespace S20BracketDataR

variable {d : ℕ} (K : S20BracketDataR d)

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
  have hspanP := K.hspan P μ hP hP0 hP1 hfin hnull hshdom (2 * b) ⟨by linarith, h2b⟩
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

end S20BracketDataR

section
open Metric
namespace S20BracketDataR

variable {d : ℕ} (K : S20BracketDataR d)

/-- A short locally dominated segment from the far left neighbourhood to the far right
neighbourhood of a cut has an actual selected contact near the cut: either a trigger
contact with access `< η` to the cut itself, or the earlier contact of an opposite-label
exterior excursion, with access `< η` to a left-branch anchor `x` while the later contact
accesses a right-branch anchor `y`. -/
theorem cut_contact {c : Space d} {left right NL NR : Set (Space d)} {θ : ℝ}
    (g : S20CutGate K.E c left right (closure K.N) K.H NL NR K.B K.η θ)
    {δ : ℝ} {FL FR : Set (Space d)} (hFL : IsClosed FL) (hFR : IsClosed FR)
    (hFLout : Disjoint FL (obox c (θ / 2)))
    (hsepFF : ∀ x ∈ FL, ∀ y ∈ FR, δ ≤ dist x y) (hsepNF : ∀ x ∈ NL, ∀ y ∈ FR, δ ≤ dist x y)
    (hsepFN : ∀ x ∈ FL, ∀ y ∈ NR, δ ≤ dist x y)
    {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hU : MapsTo P (Icc α β) K.U)
    {m : ℝ} (hmass : μ (Icc α β) ≤ ENNReal.ofReal m)
    (hBlen : (K.C : ℝ) * (m / K.lam) ≤ K.B)
    (hexcsmall : ∀ s s', α ≤ s → s ≤ s' → s' ≤ β → (∀ r ∈ Ioo s s', P r ∉ closure K.N) →
      dist (P s) (P s') < δ)
    (hPα : P α ∈ FL) (hPβ : P β ∈ FR) :
    ∃ s ∈ Icc α β, ∃ hs : P s ∈ K.H,
      (∃ hc : c ∈ K.H, K.E.internal K.H (⟨P s, hs⟩, ⟨c, hc⟩) < ENNReal.ofReal K.η) ∨
      (∃ x ∈ left, ∃ y ∈ right, ∃ hx : x ∈ K.H, ∃ hy : y ∈ K.H,
        K.E.internal K.H (⟨P s, hs⟩, ⟨x, hx⟩) < ENNReal.ofReal K.η ∧
        ∃ s' ∈ Icc α β, s < s' ∧ ∃ hs' : P s' ∈ K.H,
          K.E.internal K.H (⟨P s', hs'⟩, ⟨y, hy⟩) < ENNReal.ofReal K.η ∧
          ∃ τL τR : ℝ, α ≤ τL ∧ τL ≤ s ∧ s' ≤ τR ∧ τR ≤ β ∧
            ∀ r ∈ Ioo τL τR, P r ∉ closure K.N) := by
  have hPc : ContinuousOn P (Icc α β) := hP.mono (Icc_subset_Icc hα0 hβ1)
  -- metric continuity and the length cap on every subsegment
  have hsub : ∀ a b, α ≤ a → a ≤ b → b ≤ β →
      K.E.IsCurve P a b ∧ K.E.len P a b ≤ ENNReal.ofReal K.B := by
    intro a b ha hab hb
    have hUab : MapsTo P (Icc a b) K.U := fun t ht => hU ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hD := s20_isCurve_of_admissible K.D hadm K.hlam (hα0.trans ha) hab (hb.trans hβ1)
      hUab (fun t _ => K.hw_lo _)
    refine ⟨s20_isCurve_of_comparison K.E K.D K.hEC hD, ?_⟩
    have hlenD := s20_len_bound K.hlam (s20_len_le_of_admissible K.D hadm (hα0.trans ha) hab
      (hb.trans hβ1) hUab (fun t _ => K.hw_lo _))
      ((measure_mono (Icc_subset_Icc ha hb)).trans hmass)
    exact (s20_len_le_of_comparison K.E K.D K.hEC P a b).trans
      ((mul_le_mul_right hlenD _).trans (by
        rw [s20_coe_mul_ofReal]; exact ENNReal.ofReal_le_ofReal hBlen))
  rcases s20_cut_transition hαβ hPc isClosed_closure g.L_open g.R_open g.LR g.cover hFL hFR
      (hFLout.mono_right g.Out_sub) hsepFF (fun x hx y hy => hsepNF x (g.L_sub hx) y hy)
      (fun x hx y hy => hsepFN x hx y (g.R_sub hy)) hPα hPβ hexcsmall with
    ⟨a, b, ha, hab, hb, hmeet, hleave⟩ | ⟨τL, τR, hτL, hτLR, hτR, hPτL, hPτR, hfree⟩
  · obtain ⟨hE, hlen⟩ := hsub a b ha hab hb
    obtain ⟨t, ht, hPt, hc, hacc⟩ := g.trigger P a b hE (hPc.mono (Icc_subset_Icc ha hb))
      hlen hmeet hleave
    exact ⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, hPt, Or.inl ⟨hc, hacc⟩⟩
  · obtain ⟨hE, hlen⟩ := hsub τL τR hτL hτLR.le hτR
    obtain ⟨x, hx, y, hy, s, hs, s', hs', hss', hPs, hPs', hxH, hyH, haccx, haccy⟩ :=
      g.opposite P τL τR hE (hPc.mono (Icc_subset_Icc hτL hτR)) hlen hPτL hPτR
    exact ⟨s, ⟨hτL.trans hs.1, hs.2.trans hτR⟩, hPs, Or.inr ⟨x, hx, y, hy, hxH, hyH, haccx,
      s', ⟨hτL.trans hs'.1, hs'.2.trans hτR⟩, hss', hPs', haccy, τL, τR, hτL, hs.1, hs'.2, hτR,
      hfree⟩⟩

end S20BracketDataR
end

section
open Metric
namespace S20BracketDataR

variable {d : ℕ} (K : S20BracketDataR d)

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

end S20BracketDataR

namespace S20BracketDataR

variable {d : ℕ} (K : S20BracketDataR d)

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

end S20BracketDataR

namespace S20BracketDataR

variable {d : ℕ} (K : S20BracketDataR d)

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

end S20BracketDataR


/-- SV-20.20: for some sufficiently large **fixed** depth `n`, every admissible
chronological path at that depth without charged activity at ratio `c_A` and threshold
`b_n` has original canonical restoration with budget `ε` (= `ε₀/2`). The depth family
`K n` shares the metrics, buffer and tree, has `λ_n → 0⁺`, `η_n = λ_n²`, gate caps above
`C·A/λ_n` and `C·T₀`, and all other constants fixed; the fixed cut neighbourhoods precede
the depth, and the depth gates are given at every depth. -/
theorem exists_depth_uniform_restorationR {d : ℕ} (K : ℕ → S20BracketDataR d)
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

#print axioms exists_depth_uniform_restorationR

end

namespace S20BracketDataR

variable {d : ℕ} (K : S20BracketDataR d)

/-- XR-F14: a germ contact on any bounded incoming original arm. -/
theorem fresh_incoming_contact (Q : ℝ → Space d) (a e : ℝ) (hQ : K.E.IsCurve Q a e)
    (hc : ContinuousOn Q (Icc a e)) (hlen : K.E.len Q a e ≤ ENNReal.ofReal K.B)
    (ha : Q a ∉ K.Buf) (he : Q e ∈ closure K.N) :
    ∃ k ∈ K.T, ∃ t ∈ Icc a e, ∃ hQt : Q t ∈ K.H, ∃ hk : k ∈ K.H,
      K.E.internal K.H (⟨Q t, hQt⟩, ⟨k, hk⟩) < ENNReal.ofReal K.η :=
  K.hgate Q a e hQ hc hlen ha he

/-- XR-F14: a germ contact on any bounded outgoing original arm. -/
theorem fresh_outgoing_contact (Q : ℝ → Space d) (a e : ℝ) (hQ : K.E.IsCurve Q a e)
    (hc : ContinuousOn Q (Icc a e)) (hlen : K.E.len Q a e ≤ ENNReal.ofReal K.B)
    (ha : Q a ∈ closure K.N) (he : Q e ∉ K.Buf) :
    ∃ k ∈ K.T, ∃ t ∈ Icc a e, ∃ hQt : Q t ∈ K.H, ∃ hk : k ∈ K.H,
      K.E.internal K.H (⟨Q t, hQt⟩, ⟨k, hk⟩) < ENNReal.ofReal K.η :=
  K.exit_gate Q a e hQ hc hlen ha he

/-- XR-F14, short middle for a prescribed pair of contacts: either a full mark separates
the tree anchors, or the contacts are joined in `W` at original cost `< 2η + δtree`. -/
theorem fresh_pair_short_middle {c₀ δtree : ℝ} (MT : S20MarkedTree K.E K.D K.U K.T c₀ δtree)
    (hUW : K.U ⊆ s20W d) {x₁ x₂ k₁ k₂ : Space d} (hx₁ : x₁ ∈ K.H) (hx₂ : x₂ ∈ K.H)
    (hk₁T : k₁ ∈ K.T) (hk₂T : k₂ ∈ K.T) (hk₁H : k₁ ∈ K.H) (hk₂H : k₂ ∈ K.H)
    (hacc₁ : K.E.internal K.H (⟨x₁, hx₁⟩, ⟨k₁, hk₁H⟩) < ENNReal.ofReal K.η)
    (hacc₂ : K.E.internal K.H (⟨x₂, hx₂⟩, ⟨k₂, hk₂H⟩) < ENNReal.ofReal K.η) :
    (∃ i, k₁ ∈ MT.Lu i ∧ k₂ ∈ MT.Rv i) ∨
      K.E.internal (s20W d) (⟨x₁, K.H_sub_W hx₁⟩, ⟨x₂, K.H_sub_W hx₂⟩) <
        ENNReal.ofReal (2 * K.η + δtree) := by
  by_cases hmark : ∃ i, k₁ ∈ MT.Lu i ∧ k₂ ∈ MT.Rv i
  · exact Or.inl hmark
  right
  push Not at hmark
  have hpos : ∀ {r : ℝ} {z : ℝ≥0∞}, z < ENNReal.ofReal r → 0 < r := fun {r} {z} h => by
    by_contra hneg
    push Not at hneg
    rw [ENNReal.ofReal_of_nonpos hneg] at h
    exact absurd h (not_lt.mpr bot_le)
  have hk₁U := MT.T_sub_U hk₁T
  have hk₂U := MT.T_sub_U hk₂T
  have hEU := MT.unmarked k₁ k₂ hk₁U hk₂U hk₁T hk₂T (fun i h => hmark i h.1 h.2)
  have hδ := hpos hEU
  have hη := hpos hacc₁
  have hx₁W := K.H_sub_W hx₁
  have hx₂W := K.H_sub_W hx₂
  have hk₁W := hUW hk₁U
  have hk₂W := hUW hk₂U
  have e1 : K.E.internal (s20W d) (⟨x₁, hx₁W⟩, ⟨k₁, hk₁W⟩) < ENNReal.ofReal K.η :=
    (K.E.internal_anti K.H_sub_W ⟨x₁, hx₁⟩ ⟨k₁, hk₁H⟩).trans_lt hacc₁
  have e2 : K.E.internal (s20W d) (⟨k₁, hk₁W⟩, ⟨k₂, hk₂W⟩) < ENNReal.ofReal δtree :=
    (K.E.internal_anti hUW ⟨k₁, hk₁U⟩ ⟨k₂, hk₂U⟩).trans_lt hEU
  have e3 : K.E.internal (s20W d) (⟨k₂, hk₂W⟩, ⟨x₂, hx₂W⟩) < ENNReal.ofReal K.η := by
    rw [K.E.internal_comm]
    exact (K.E.internal_anti K.H_sub_W ⟨x₂, hx₂⟩ ⟨k₂, hk₂H⟩).trans_lt hacc₂
  calc K.E.internal (s20W d) (⟨x₁, hx₁W⟩, ⟨x₂, hx₂W⟩)
      ≤ K.E.internal (s20W d) (⟨x₁, hx₁W⟩, ⟨k₁, hk₁W⟩) +
        K.E.internal (s20W d) (⟨k₁, hk₁W⟩, ⟨x₂, hx₂W⟩) := K.E.internal_triangle _ _ _ _
    _ ≤ K.E.internal (s20W d) (⟨x₁, hx₁W⟩, ⟨k₁, hk₁W⟩) +
        (K.E.internal (s20W d) (⟨k₁, hk₁W⟩, ⟨k₂, hk₂W⟩) +
          K.E.internal (s20W d) (⟨k₂, hk₂W⟩, ⟨x₂, hx₂W⟩)) :=
        add_le_add le_rfl (K.E.internal_triangle _ _ _ _)
    _ < ENNReal.ofReal K.η + (ENNReal.ofReal δtree + ENNReal.ofReal K.η) :=
        ENNReal.add_lt_add e1 (ENNReal.add_lt_add e2 e3)
    _ = ENNReal.ofReal (2 * K.η + δtree) := by
        rw [← ENNReal.ofReal_add hδ.le hη.le, ← ENNReal.ofReal_add hη.le (by positivity)]
        congr 1
        ring

/-- XR-F14 for one incoming and one outgoing bounded original arm: each has a germ contact,
and either a full mark separates their tree anchors or the two contacts are joined in `W`
at original cost `< 2η + δtree`. -/
theorem fresh_arms_restore {c₀ δtree : ℝ} (MT : S20MarkedTree K.E K.D K.U K.T c₀ δtree)
    (hUW : K.U ⊆ s20W d)
    (Q₁ : ℝ → Space d) (a₁ e₁ : ℝ) (hQ₁ : K.E.IsCurve Q₁ a₁ e₁)
    (hc₁ : ContinuousOn Q₁ (Icc a₁ e₁)) (hlen₁ : K.E.len Q₁ a₁ e₁ ≤ ENNReal.ofReal K.B)
    (ha₁ : Q₁ a₁ ∉ K.Buf) (he₁ : Q₁ e₁ ∈ closure K.N)
    (Q₂ : ℝ → Space d) (a₂ e₂ : ℝ) (hQ₂ : K.E.IsCurve Q₂ a₂ e₂)
    (hc₂ : ContinuousOn Q₂ (Icc a₂ e₂)) (hlen₂ : K.E.len Q₂ a₂ e₂ ≤ ENNReal.ofReal K.B)
    (ha₂ : Q₂ a₂ ∈ closure K.N) (he₂ : Q₂ e₂ ∉ K.Buf) :
    ∃ t₁ ∈ Icc a₁ e₁, ∃ t₂ ∈ Icc a₂ e₂, ∃ k₁ ∈ K.T, ∃ k₂ ∈ K.T,
      ∃ h₁ : Q₁ t₁ ∈ K.H, ∃ h₂ : Q₂ t₂ ∈ K.H,
      ((∃ i, k₁ ∈ MT.Lu i ∧ k₂ ∈ MT.Rv i) ∨
        K.E.internal (s20W d) (⟨Q₁ t₁, K.H_sub_W h₁⟩, ⟨Q₂ t₂, K.H_sub_W h₂⟩) <
          ENNReal.ofReal (2 * K.η + δtree)) := by
  obtain ⟨k₁, hk₁T, t₁, ht₁, h₁, hk₁H, hacc₁⟩ :=
    K.fresh_incoming_contact Q₁ a₁ e₁ hQ₁ hc₁ hlen₁ ha₁ he₁
  obtain ⟨k₂, hk₂T, t₂, ht₂, h₂, hk₂H, hacc₂⟩ :=
    K.fresh_outgoing_contact Q₂ a₂ e₂ hQ₂ hc₂ hlen₂ ha₂ he₂
  exact ⟨t₁, ht₁, t₂, ht₂, k₁, hk₁T, k₂, hk₂T, h₁, h₂,
    K.fresh_pair_short_middle MT hUW h₁ h₂ hk₁T hk₂T hk₁H hk₂H hacc₁ hacc₂⟩

/-- XR-F14, the marked case for prescribed contacts (SV-20.19, the marked alternative of
`fixed_depth_contract`): two germ contacts at times `a ≤ t` of an admissible chronological
path, with middle mass at most `T₀λ` and tree anchors separated by a full mark
(`k₁ ∈ Lu i`, `k₂ ∈ Rv i`), give a charged active interval. With
`fresh_pair_short_middle` this is the full gate conclusion for a fresh pair of contacts:
either the original path is active or the contacts are joined at cost `< 2η + δtree`. -/
theorem marked_middle_active {c₀ δtree : ℝ} (MT : S20MarkedTree K.E K.D K.U K.T c₀ δtree)
    (Fu : ∀ i, S20CutFixed (MT.u i) (MT.Lu i) (MT.Ru i))
    (Fv : ∀ i, S20CutFixed (MT.v i) (MT.Lv i) (MT.Rv i))
    (gu : ∀ i, S20CutGate K.E (MT.u i) (MT.Lu i) (MT.Ru i) (closure K.N) K.H (Fu i).NL
      (Fu i).NR K.B K.η (Fu i).θ)
    (gv : ∀ i, S20CutGate K.E (MT.v i) (MT.Lv i) (MT.Rv i) (closure K.N) K.H (Fv i).NL
      (Fv i).NR K.B K.η (Fv i).θ)
    {εN εT δsm δbig bar ζ : ℝ} (hδsm : 0 < δsm) (hδbig : 0 ≤ δbig) (hεN : 0 ≤ εN)
    (hεT : 0 ≤ εT)
    (hbar : ∀ x y, x ∈ K.U → y ∈ K.U → K.E (x, y) < ENNReal.ofReal bar → dist x y < δsm)
    (hζ : ∀ x y (hx : x ∈ K.U) (hy : y ∈ K.U), x ∈ K.T → y ∈ K.T →
      K.E.internal K.U (⟨x, hx⟩, ⟨y, hy⟩) < ENNReal.ofReal ζ → MT.dT x y < εT)
    (hDlsc : ∀ i x y, dist x (MT.u i) < δsm + δbig → dist y (MT.v i) < δsm + δbig →
      ENNReal.ofReal (MT.aR i) < K.D (x, y))
    (hδu : ∀ i, δsm ≤ (Fu i).δ) (hδv : ∀ i, δsm ≤ (Fv i).δ)
    (huv : ∀ i, 2 * (δsm + δbig) ≤ dist (MT.u i) (MT.v i))
    (hLu_v : ∀ i, Disjoint (MT.Lu i) (obox (MT.v i) (Fv i).θ))
    (hv_u : ∀ i, MT.v i ∉ obox (MT.u i) (Fu i).θ)
    (hnear_u : ∀ i, ∀ x ∈ K.T, x ∈ obox (MT.u i) (Fu i).θ → MT.dT x (MT.u i) < εN)
    (hnear_v : ∀ i, ∀ x ∈ K.T, x ∈ obox (MT.v i) (Fv i).θ → MT.dT x (MT.v i) < εN)
    (hboxu : ∀ i x, x ∈ obox (MT.u i) (Fu i).θ → dist x (MT.u i) < δbig)
    (hboxv : ∀ i x, x ∈ obox (MT.v i) (Fv i).θ →
      dist x (MT.v i) < δbig ∧ δsm + dist x (MT.v i) ≤ (Fu i).δ)
    (hη : 0 ≤ K.η) {cA b T₀ : ℝ} (hcA : 0 < cA) (hb : 0 < b) (hbT : b < T₀ * K.lam)
    (hin_mass : T₀ * K.lam < K.a₀ * K.ain) (hout_mass : T₀ * K.lam < K.a₀ * K.aout)
    (hBcap : (K.C : ℝ) * (T₀ * K.lam / K.lam) ≤ K.B)
    (hexc_bar : (K.C : ℝ) * (T₀ * K.lam / K.a₀) < bar)
    (hacc_bar : K.η + εT < bar)
    (hmod : 2 * K.η + (K.C : ℝ) * (T₀ * K.lam / K.a₀) < ζ)
    (hratio : ∀ i, 2 * (K.η + K.lam * (εN + εT)) + K.lam * (c₀ * MT.aR i) ≤
      cA * (K.lam * MT.aR i))
    (hbmark : ∀ i, b < K.lam * MT.aR i)
    {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ)
    {a t : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) (ht1 : t ≤ 1)
    {k₁ k₂ : Space d} (hk₁T : k₁ ∈ K.T) (hk₂T : k₂ ∈ K.T) (hPaH : P a ∈ K.H)
    (hPtH : P t ∈ K.H) (hk₁H : k₁ ∈ K.H) (hk₂H : k₂ ∈ K.H)
    (hacc₁ : K.E.internal K.H (⟨P a, hPaH⟩, ⟨k₁, hk₁H⟩) < ENNReal.ofReal K.η)
    (hacc₂ : K.E.internal K.H (⟨P t, hPtH⟩, ⟨k₂, hk₂H⟩) < ENNReal.ofReal K.η)
    (hmass : μ (Icc a t) ≤ ENNReal.ofReal (T₀ * K.lam))
    (hmark : ∃ i, k₁ ∈ MT.Lu i ∧ k₂ ∈ MT.Rv i) :
    S20.LocalActiveWithOwnCharge K.E K.w K.U (s20W d) cA b P μ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  haveI := MT.fin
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
  obtain ⟨i, hk₁L, hk₂R⟩ := hmark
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

/-- XR-F14, the long-middle case for prescribed contacts (SV-20.17): two germ contacts at
times `s ≤ t` whose middle carries chronological mass above `T₀λ` give a charged active
interval. -/
theorem long_middle_active (hη : 0 ≤ K.η) (hLT : 0 ≤ K.LT) {cA b T₀ : ℝ} (hcA : 0 < cA)
    (hb : 0 < b) (hbT : b < T₀ * K.lam) (hbout : b < K.a₀ * K.aout)
    (hlong : 2 * K.η + K.lam * K.LT < cA * (T₀ * K.lam))
    {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst' : s ≤ t) (ht1 : t ≤ 1)
    (hsg : K.GermContact P s) (htg : K.GermContact P t)
    (hlarge : ENNReal.ofReal (T₀ * K.lam) < μ (Icc s t)) :
    S20.LocalActiveWithOwnCharge K.E K.w K.U (s20W d) cA b P μ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K.hr
  have hfin : IsFiniteMeasure μ := hadm.1
  have hnull : NullSingletonClass μ := hadm.2.1
  have hT0 : 0 < T₀ * K.lam := hb.trans hbT
  have hst : s < t := s20_lt_of_mass_pos hT0 hst' hlarge.le
  have hPsU : P s ∈ K.U := K.H_sub_U (K.germ_mem_H hsg)
  have hPtU : P t ∈ K.U := K.H_sub_U (K.germ_mem_H htg)
  refine ⟨s, t, hs0, hst, ht1, hPsU, hPtU,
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
      (s20_rad_cont_on (hP.mono (Icc_subset_Icc hs0 (hv.2.trans ht1)))) h9 hrs
      (by linarith)
    have havoid : ∀ u ∈ Icc α β, P u ∉ closure K.N := fun u hu hN => by
      have := (K.hZ (Or.inr hN)).2
      linarith [(hbet u hu).1]
    have hU' : MapsTo P (Icc α β) K.U := fun u hu =>
      K.hU' _ (by linarith [(hbet u hu).1, K.ht₁₂]) (hbet u hu).2
    have hW' : MapsTo P (Icc α β) (s20W d) := fun u hu => by
      show s20Rad (P u) < 4
      linarith [(hbet u hu).2]
    have hlen := s20_len_le_of_admissible K.D hadm (hs0.trans hα) hαβ.le
      (hβ.trans (hv.2.trans ht1)) hU' (fun u hu => K.hw_off _ (havoid u hu))
    have hmo : ENNReal.ofReal (K.a₀ * K.aout) ≤ μ (Icc α β) := by
      rw [ENNReal.ofReal_mul K.ha₀.le]
      exact (mul_le_mul_right ((K.hout _ _ hrα hrβ).trans (K.D.le_len P hαβ.le)) _).trans
        hlen
    exact ⟨α, β, hα, hαβ.le, hβ.trans hv.2, hW',
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hb.trans hbout)).mpr hbout) hmo⟩

/-- XR-F14, the core alternative for prescribed contacts (SV-20.17): two contacts of any
type (germ or core) at times `s ≤ t` with an untouched gap crossing `[γ₁, γ₂] ⊆ [s, t]`
inside `W` (chronological mass `≥ a₀ agap`, as produced by `left_contact`/`right_contact`
for a core contact) give a charged active interval. Hence fresh contacts of an original
path with no active interval are germs whenever such a gap crossing lies between them. -/
theorem gap_middle_active (hη₀ : 0 ≤ K.η₀) (hη : 0 ≤ K.η) (hLT : 0 ≤ K.LT) {cA b : ℝ}
    (hcA : 0 < cA) (hb : 0 < b) (hbgap : b < K.a₀ * K.agap)
    (hcore : 2 * K.η₀ + 2 * K.η + K.lam * K.LT < cA * (K.a₀ * K.agap))
    {P : ℝ → Space d} {μ : Measure ℝ} (hnull : NullSingletonClass μ)
    {s t γ₁ γ₂ : ℝ} (hs0 : 0 ≤ s) (hsγ : s ≤ γ₁) (hγ : γ₁ ≤ γ₂) (hγt : γ₂ ≤ t) (ht1 : t ≤ 1)
    (hsA : K.AnyContact P s) (htA : K.AnyContact P t)
    (hgW : MapsTo P (Icc γ₁ γ₂) (s20W d))
    (hgm : ENNReal.ofReal (K.a₀ * K.agap) ≤ μ (Icc γ₁ γ₂)) :
    S20.LocalActiveWithOwnCharge K.E K.w K.U (s20W d) cA b P μ := by
  have hgap0 : 0 < K.a₀ * K.agap := hb.trans hbgap
  have hγlt : γ₁ < γ₂ := s20_lt_of_mass_pos hgap0 hγ hgm
  have hst : s < t := lt_of_le_of_lt hsγ (hγlt.trans_le hγt)
  have hmass : ENNReal.ofReal (K.a₀ * K.agap) ≤ μ (Icc s t) :=
    hgm.trans (measure_mono (Icc_subset_Icc hsγ hγt))
  exact ⟨s, t, hs0, hst, ht1, K.any_mem_U hsA, K.any_mem_U htA,
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hgap0).mpr hbgap) hmass,
    (K.any_cost hη₀ hη hLT hsA htA).trans_lt (s20_active_ratio hcA hgap0 hmass hcore),
    γ₁, γ₂, hsγ, hγ, hγt, hgW,
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hgap0).mpr hbgap) hgm⟩

/-- **XR-F14, the gate conclusion for a fresh pair (paper lines 5088–5100).** Two germ
contacts at prescribed times `a ≤ t` of an admissible chronological path with no charged
active interval are joined in `W` at original internal cost `< 2η + δtree`: a heavy middle
would be active (`long_middle_active`), a marked anchor route would be active
(`marked_middle_active`), and otherwise (13.35) applies (`fresh_pair_short_middle`). -/
theorem fresh_pair_gate {c₀ δtree : ℝ} (MT : S20MarkedTree K.E K.D K.U K.T c₀ δtree)
    (Fu : ∀ i, S20CutFixed (MT.u i) (MT.Lu i) (MT.Ru i))
    (Fv : ∀ i, S20CutFixed (MT.v i) (MT.Lv i) (MT.Rv i))
    (gu : ∀ i, S20CutGate K.E (MT.u i) (MT.Lu i) (MT.Ru i) (closure K.N) K.H (Fu i).NL
      (Fu i).NR K.B K.η (Fu i).θ)
    (gv : ∀ i, S20CutGate K.E (MT.v i) (MT.Lv i) (MT.Rv i) (closure K.N) K.H (Fv i).NL
      (Fv i).NR K.B K.η (Fv i).θ)
    {εN εT δsm δbig bar ζ : ℝ} (hδsm : 0 < δsm) (hδbig : 0 ≤ δbig) (hεN : 0 ≤ εN)
    (hεT : 0 ≤ εT) (hUW : K.U ⊆ s20W d)
    (hbar : ∀ x y, x ∈ K.U → y ∈ K.U → K.E (x, y) < ENNReal.ofReal bar → dist x y < δsm)
    (hζ : ∀ x y (hx : x ∈ K.U) (hy : y ∈ K.U), x ∈ K.T → y ∈ K.T →
      K.E.internal K.U (⟨x, hx⟩, ⟨y, hy⟩) < ENNReal.ofReal ζ → MT.dT x y < εT)
    (hDlsc : ∀ i x y, dist x (MT.u i) < δsm + δbig → dist y (MT.v i) < δsm + δbig →
      ENNReal.ofReal (MT.aR i) < K.D (x, y))
    (hδu : ∀ i, δsm ≤ (Fu i).δ) (hδv : ∀ i, δsm ≤ (Fv i).δ)
    (huv : ∀ i, 2 * (δsm + δbig) ≤ dist (MT.u i) (MT.v i))
    (hLu_v : ∀ i, Disjoint (MT.Lu i) (obox (MT.v i) (Fv i).θ))
    (hv_u : ∀ i, MT.v i ∉ obox (MT.u i) (Fu i).θ)
    (hnear_u : ∀ i, ∀ x ∈ K.T, x ∈ obox (MT.u i) (Fu i).θ → MT.dT x (MT.u i) < εN)
    (hnear_v : ∀ i, ∀ x ∈ K.T, x ∈ obox (MT.v i) (Fv i).θ → MT.dT x (MT.v i) < εN)
    (hboxu : ∀ i x, x ∈ obox (MT.u i) (Fu i).θ → dist x (MT.u i) < δbig)
    (hboxv : ∀ i x, x ∈ obox (MT.v i) (Fv i).θ →
      dist x (MT.v i) < δbig ∧ δsm + dist x (MT.v i) ≤ (Fu i).δ)
    (hη : 0 ≤ K.η) (hLT : 0 ≤ K.LT) {cA b T₀ : ℝ} (hcA : 0 < cA) (hb : 0 < b)
    (hbT : b < T₀ * K.lam) (hbout : b < K.a₀ * K.aout)
    (hlong : 2 * K.η + K.lam * K.LT < cA * (T₀ * K.lam))
    (hin_mass : T₀ * K.lam < K.a₀ * K.ain) (hout_mass : T₀ * K.lam < K.a₀ * K.aout)
    (hBcap : (K.C : ℝ) * (T₀ * K.lam / K.lam) ≤ K.B)
    (hexc_bar : (K.C : ℝ) * (T₀ * K.lam / K.a₀) < bar)
    (hacc_bar : K.η + εT < bar)
    (hmod : 2 * K.η + (K.C : ℝ) * (T₀ * K.lam / K.a₀) < ζ)
    (hratio : ∀ i, 2 * (K.η + K.lam * (εN + εT)) + K.lam * (c₀ * MT.aR i) ≤
      cA * (K.lam * MT.aR i))
    (hbmark : ∀ i, b < K.lam * MT.aR i)
    {P : ℝ → Space d} {μ : Measure ℝ} (hP : ContinuousOn P (Icc 0 1))
    (hadm : S20.ChronologicalAdmissible K.D K.w K.U P μ)
    (hno : ¬ S20.LocalActiveWithOwnCharge K.E K.w K.U (s20W d) cA b P μ)
    {a t : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) (ht1 : t ≤ 1)
    (hga : K.GermContact P a) (hgt : K.GermContact P t) :
    K.E.internal (s20W d) (⟨P a, K.H_sub_W (K.germ_mem_H hga)⟩,
      ⟨P t, K.H_sub_W (K.germ_mem_H hgt)⟩) < ENNReal.ofReal (2 * K.η + δtree) := by
  have hmass : μ (Icc a t) ≤ ENNReal.ofReal (T₀ * K.lam) := by
    by_contra hlarge
    exact hno (K.long_middle_active hη hLT hcA hb hbT hbout hlong hP hadm ha0 hat ht1 hga hgt
      (not_le.mp hlarge))
  obtain ⟨k₁, hk₁T, hPaH, hk₁H, hacc₁⟩ := hga
  obtain ⟨k₂, hk₂T, hPtH, hk₂H, hacc₂⟩ := hgt
  rcases K.fresh_pair_short_middle MT hUW hPaH hPtH hk₁T hk₂T hk₁H hk₂H hacc₁ hacc₂ with
    hmark | hcheap
  · exact absurd (K.marked_middle_active MT Fu Fv gu gv hδsm hδbig hεN hεT hbar hζ hDlsc hδu
      hδv huv hLu_v hv_u hnear_u hnear_v hboxu hboxv hη hcA hb hbT hin_mass hout_mass hBcap
      hexc_bar hacc_bar hmod hratio hbmark hP hadm ha0 hat ht1 hk₁T hk₂T hPaH hPtH hk₁H hk₂H
      hacc₁ hacc₂ hmass hmark) hno
  · exact hcheap

end S20BracketDataR

/-- The depth-independent data of SV-20.16–SV-20.20 at one sample. -/
structure S20FixedDataR (d : ℕ) where
  E : ExtMetric (Space d)
  D : ExtMetric (Space d)
  C : ℝ≥0
  hEC : ∀ x y, E (x, y) ≤ C * D (x, y)
  /-- annular path buffer, tree, open region around the tree, attachment band, baseline
  carrier, menu, span-cap shells and ends -/
  U : Set (Space d)
  T : Set (Space d)
  H : Set (Space d)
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
  i₁ : ℝ
  i₂ : ℝ
  /-- constants -/
  a₀ : ℝ
  agap : ℝ
  acoll : ℝ
  aout : ℝ
  ain : ℝ
  A : ℝ
  M : ℝ
  η₀ : ℝ
  LT : ℝ
  csh : ℝ
  /-- the baseline weight (SV-20.15) -/
  w₀ : Space d → ℝ
  -- geometry
  hGc : IsCompact G
  hGann : G ⊆ {x | t₁ < s20Rad x ∧ s20Rad x < t₂}
  hH : H ⊆ {x | t₁ < s20Rad x ∧ s20Rad x < t₂}
  hHo : IsOpen H
  hTc : IsCompact T
  hTH : T ⊆ H
  hns : ∀ x ∈ T, E.Nonsingular x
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
  -- baseline weight
  ha₀ : 0 < a₀
  hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀
  hw₀supp : tsupport (fun x => w₀ x - 1) ⊆ G
  hw₀b : ∀ x, a₀ ≤ w₀ x ∧ w₀ x ≤ 1
  hw₀sh : ∀ x ∈ shells, w₀ x = 1
  hshH : Disjoint shells H
  hshU : shells ⊆ U
  -- crossings (SV-20.15)
  hgap : ∀ x y, s20Rad x = r₀ → s20Rad y = g₁ → ENNReal.ofReal agap ≤ D (x, y)
  hcoll : ∀ x y, s20Rad x = ρe → s20Rad y = ρc → ENNReal.ofReal acoll ≤ D (x, y)
  hout : ∀ x y, s20Rad x = e₁ → s20Rad y = e₂ → ENNReal.ofReal aout ≤ D (x, y)
  hin : ∀ x y, s20Rad x = i₂ → s20Rad y = i₁ → ENNReal.ofReal ain ≤ D (x, y)
  -- the span cap (SV-20.15)
  hspan : ∀ (P : ℝ → Space d) (μ : Measure ℝ),
      ContinuousOn P (Icc (0 : ℝ) 1) → P 0 ∉ s20W d → P 1 ∉ s20W d →
      IsFiniteMeasure μ → NullSingletonClass μ →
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
  -- tree routes (SV-20.10)
  hroutes : S16CarrierRoutes E T (ENNReal.ofReal LT)

namespace S20FixedDataR

variable {d : ℕ} (F : S20FixedDataR d)

/-- The bracketing data of SV-20.17 at one depth, from the fixed data and the depth
choices (tube, gate buffer, weight, profile, `λ`, `η`, gate cap). -/
def toBracket (N Buf : Set (Space d)) (w f : Space d → ℝ) (lam η B : ℝ)
    (hNH : closure N ⊆ F.H) (hBufH : Buf ⊆ F.H) (hlam : 0 < lam)
    (hw_lo : ∀ x, lam ≤ w x) (hw_w₀ : ∀ x, w x ≤ F.w₀ x) (hwT : ∀ x ∈ F.T, w x ≤ lam)
    (hwN : EqOn w F.w₀ Nᶜ) (hfs : ∀ x, 0 < f x → x ∈ F.G ∪ closure N)
    (hgate : ∀ (Q : ℝ → Space d) (a e : ℝ), F.E.IsCurve Q a e → ContinuousOn Q (Icc a e) →
      F.E.len Q a e ≤ ENNReal.ofReal B → Q a ∉ Buf → Q e ∈ closure N →
      ∃ k ∈ F.T, ∃ t ∈ Icc a e, ∃ hQt : Q t ∈ F.H, ∃ hk : k ∈ F.H,
        F.E.internal F.H (⟨Q t, hQt⟩, ⟨k, hk⟩) < ENNReal.ofReal η) :
    S20BracketDataR d where
  E := F.E
  D := F.D
  C := F.C
  hEC := F.hEC
  U := F.U
  w := w
  f := f
  T := F.T
  N := N
  H := F.H
  Buf := Buf
  band := F.band
  G := F.G
  menu := F.menu
  shells := F.shells
  ends := F.ends
  t₁ := F.t₁
  t₂ := F.t₂
  ρc := F.ρc
  ρe := F.ρe
  e₁ := F.e₁
  e₂ := F.e₂
  r₀ := F.r₀
  r₁ := F.r₁
  g₁ := F.g₁
  i₁ := F.i₁
  i₂ := F.i₂
  lam := lam
  a₀ := F.a₀
  agap := F.agap
  acoll := F.acoll
  aout := F.aout
  ain := F.ain
  A := F.A
  M := F.M
  B := B
  η₀ := F.η₀
  η := η
  LT := F.LT
  csh := F.csh
  hG := F.hGc.isClosed
  hZ := union_subset F.hGann (hNH.trans F.hH)
  hBuf := hBufH.trans F.hH
  hH := F.hH
  hbandU := F.hbandU
  hendsU := F.hendsU
  hT := F.hT
  hband := F.hband
  hbandW := F.hbandW
  hGr := F.hGr
  hU := F.hU
  hends := F.hends
  hr := F.hr
  ht₁₂ := F.ht₁₂
  hi := F.hi
  hlam := hlam
  ha₀ := F.ha₀
  hw_lo := hw_lo
  hw_hi := fun x => (hw_w₀ x).trans (F.hw₀b x).2
  hwT := hwT
  hw_off := fun x hx => by
    rw [hwN (fun h => hx (subset_closure h))]
    exact (F.hw₀b x).1
  hw_sh := fun x hx => by
    rw [hwN (fun h => Set.disjoint_left.mp F.hshH hx (hNH (subset_closure h)))]
    exact F.hw₀sh x hx
  hshU := F.hshU
  hf := hfs
  hgap := F.hgap
  hcoll := F.hcoll
  hout := F.hout
  hin := F.hin
  hspan := F.hspan
  hmenuT := F.hmenuT
  hmenu := F.hmenu
  hgate := hgate
  hroutes := F.hroutes

end S20FixedDataR

/-- **SV-20.16–SV-20.20 assembled.** From the fixed data, the marked protected tree with
its branch decomposition at the cuts, and the fixed numerical choices, some depth
`λ = s20Depth a₀ n < a₀` gives a pure profile `f` (smooth, nonnegative, compactly
supported in `G ∪ H ⊆ O`) whose literal discount `exp(-ξ f)` equals `λ` on the tree and
`w₀` off the tube, together with a positive threshold `b`, satisfying the universal
chronological contract of SV-20.20 at ratio `c_A` and inactive budget `ε`. -/
theorem exists_fixed_depth_contractR {d : ℕ} (F : S20FixedDataR d)
    (haccess : GermAccessInput F.E) {ξ : ℝ} (hξ : 0 < ξ) {O : Set (Space d)}
    (hO : F.G ∪ F.H ⊆ O)
    (hDlscF : LowerSemicontinuous (fun p : Space d × Space d => F.D p))
    {c₀ δtree : ℝ} (MT : S20MarkedTree F.E F.D F.U F.T c₀ δtree)
    (hLuc : ∀ i, IsCompact (MT.Lu i)) (hRuc : ∀ i, IsCompact (MT.Ru i))
    (hLvc : ∀ i, IsCompact (MT.Lv i)) (hRvc : ∀ i, IsCompact (MT.Rv i))
    (hLuRu : ∀ i, MT.Lu i ∩ MT.Ru i = {MT.u i}) (hLvRv : ∀ i, MT.Lv i ∩ MT.Rv i = {MT.v i})
    (hLuRuT : ∀ i, MT.Lu i ∪ MT.Ru i = F.T) (hLvRvT : ∀ i, MT.Lv i ∪ MT.Rv i = F.T)
    (hvLu : ∀ i, MT.v i ∉ MT.Lu i) (huv_ne : ∀ i, MT.u i ≠ MT.v i)
    (hnearU : ∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ F.T, x ∈ obox (MT.u i) θ → MT.dT x (MT.u i) < ε)
    (hnearV : ∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ F.T, x ∈ obox (MT.v i) θ → MT.dT x (MT.v i) < ε)
    (hbarrier : ∀ δ > 0, ∃ b > 0, ∀ x y, x ∈ F.U → y ∈ F.U →
      F.E (x, y) < ENNReal.ofReal b → dist x y < δ)
    (hUW : F.U ⊆ s20W d)
    {cA T₀ ε amin : ℝ}
    (hM : (F.C : ℝ) * (F.A / F.a₀) ≤ F.M) (hη₀ : 0 ≤ F.η₀) (hLT : 0 ≤ F.LT) (hcA : 0 < cA)
    (hcsh : F.csh ≤ cA) (hT₀ : 0 < T₀) (hagap : 0 < F.agap) (hacoll : 0 < F.acoll)
    (haout : 0 < F.aout) (hain : 0 < F.ain) (hamin : 0 < amin) (hc₀ : c₀ < cA)
    (hcore0 : 2 * F.η₀ < cA * (F.a₀ * F.agap)) (hlong0 : F.LT < cA * T₀)
    (hrest0 : δtree < ε) (haR : ∀ i, amin ≤ MT.aR i) :
    ∃ (lam : ℝ) (f : S20.PureProfile O), 0 < lam ∧ lam < F.a₀ ∧
      (∀ x, lam ≤ S20.discount ξ f.1 x ∧ S20.discount ξ f.1 x ≤ F.w₀ x) ∧
      EqOn (S20.discount ξ f.1) (fun _ => lam) F.T ∧
      0 < s20Threshold F.a₀ F.agap F.acoll F.aout T₀ amin lam ∧
      S20.LocalChronologicalContract F.E F.D (S20.discount ξ f.1) f.1 F.U (s20W d) cA
        (s20Threshold F.a₀ F.agap F.acoll F.aout T₀ amin lam) ε := by
  classical
  have := MT.fin
  -- the fixed choices (before the depth)
  obtain ⟨εN, εT, δsm, δbig, bar, ζ, Fu, Fv, hεN, hεT, hζ, hδsm, hδbig, hbar0, hratio0,
      hθu, hθv, hbar, hζK, hDlsc, hδu, hδv, huv, hLu_v, hv_u, hnear_u, hnear_v, hboxu,
      hboxv⟩ :=
    s20_exists_fixed_choices hDlscF MT hLuc hRuc hLvc hRvc (fun i => (hLuRu i).subset)
      (fun i => (hLvRv i).subset) hvLu huv_ne hnearU hnearV hbarrier
      (gap := (cA - c₀) * amin) (mul_pos (sub_pos.mpr hc₀) hamin)
  -- the depth parameters
  set lam : ℕ → ℝ := s20Depth F.a₀ with hlamdef
  have hlam0 : ∀ n, 0 < lam n := s20Depth_pos F.ha₀
  set B : ℕ → ℝ := fun n => max ((F.C : ℝ) * (F.A / lam n)) ((F.C : ℝ) * T₀) with hBdef
  -- the cut family
  let cuts : MT.ι ⊕ MT.ι → Space d := Sum.elim MT.u MT.v
  let left : MT.ι ⊕ MT.ι → Set (Space d) := Sum.elim MT.Lu MT.Lv
  let right : MT.ι ⊕ MT.ι → Set (Space d) := Sum.elim MT.Ru MT.Rv
  let NL : MT.ι ⊕ MT.ι → Set (Space d) := Sum.elim (fun i => (Fu i).NL) (fun i => (Fv i).NL)
  let NR : MT.ι ⊕ MT.ι → Set (Space d) := Sum.elim (fun i => (Fu i).NR) (fun i => (Fv i).NR)
  let θ : MT.ι ⊕ MT.ι → ℝ := Sum.elim (fun i => (Fu i).θ) (fun i => (Fv i).θ)
  -- the depth gates at every depth
  have hgates := fun n => s20_exists_depth_gates F.E haccess F.hTc F.hHo F.hTH F.hns
    cuts left right NL NR θ
    (by rintro (i | i); exacts [hLuc i, hLvc i]) (by rintro (i | i); exacts [hRuc i, hRvc i])
    (by rintro (i | i); exacts [hLuRu i, hLvRv i])
    (by rintro (i | i); exacts [hLuRuT i, hLvRvT i])
    (by rintro (i | i); exacts [(Fu i).NL_open, (Fv i).NL_open])
    (by rintro (i | i); exacts [(Fu i).NR_open, (Fv i).NR_open])
    (by rintro (i | i); exacts [(Fu i).left_sub, (Fv i).left_sub])
    (by rintro (i | i); exacts [(Fu i).right_sub, (Fv i).right_sub])
    (by rintro (i | i); exacts [hθu i, hθv i])
    (B n) (lam n ^ 2) (by have := hlam0 n; positivity)
  choose N Buf hNo hTN hNc hNH hBufH hgate hcut using hgates
  -- the discount weights at every depth
  have hweights := fun n => exists_discount_weight F.hTc (hNo n) (hTN n) (hNc n) F.hGc
    F.w₀ F.hw₀ F.hw₀supp F.ha₀ (hlam0 n) (s20Depth_lt F.ha₀ n).le hξ F.hw₀b
  choose w f hw hwb hwT hwN hfdef hf hfc hfs hf0 hexp using hweights
  -- the depth family
  let K : ℕ → S20BracketDataR d := fun n => F.toBracket (N n) (Buf n) (w n) (f n) (lam n)
    (lam n ^ 2) (B n) (hNH n) (hBufH n) (hlam0 n) (fun x => (hwb n x).1)
    (fun x => (hwb n x).2) (fun x hx => (hwT n hx).le) (hwN n)
    (fun x hx => hfs n (subset_tsupport _ (ne_of_gt hx)))
    (hgate n)
  have hK : ∀ n, K n = F.toBracket (N n) (Buf n) (w n) (f n) (lam n)
    (lam n ^ 2) (B n) (hNH n) (hBufH n) (hlam0 n) (fun x => (hwb n x).1)
    (fun x => (hwb n x).2) (fun x hx => (hwT n hx).le) (hwN n)
    (fun x hx => hfs n (subset_tsupport _ (ne_of_gt hx))) (hgate n) := fun n => rfl
  let gu : ∀ n i, S20CutGate (K n).E (MT.u i) (MT.Lu i) (MT.Ru i)
      (closure (K n).N) (K n).H (Fu i).NL (Fu i).NR (K n).B (K n).η (Fu i).θ :=
    fun n i => (hcut n (Sum.inl i)).some
  let gv : ∀ n i, S20CutGate (K n).E (MT.v i) (MT.Lv i) (MT.Rv i)
      (closure (K n).N) (K n).H (Fv i).NL (Fv i).NR (K n).B (K n).η (Fv i).θ :=
    fun n i => (hcut n (Sum.inr i)).some
  obtain ⟨n, hn⟩ := exists_depth_uniform_restorationR K (E := F.E) (D := F.D) (U := F.U)
    (T := F.T) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) MT Fu Fv gu gv
    hlam0 (s20Depth_tendsto_zero F.a₀) (C := (F.C : ℝ)) (A := F.A) (a₀ := F.a₀)
    (η₀ := F.η₀) (LT := F.LT) (csh := F.csh) (agap := F.agap) (acoll := F.acoll)
    (aout := F.aout) (ain := F.ain) (M := F.M) (T₀ := T₀)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun n => ⟨le_max_left _ _, le_max_right _ _⟩)
    hM hη₀ hLT hcA hcsh hT₀ hagap hacoll haout hain hamin hεN hεT hζ hδsm hδbig hc₀.le
    hcore0 hlong0 hbar0 hratio0 hrest0 haR hUW hbar hζK hDlsc hδu hδv huv hLu_v hv_u
    hnear_u hnear_v hboxu hboxv
  have hdisc : S20.discount ξ (f n) = w n := funext fun x => hexp n x
  let fp : S20.PureProfile O :=
    ⟨f n, ⟨hf n, hfc n, (hfs n).trans (union_subset_union_right _ (hNH n) |>.trans hO)⟩,
      hf0 n⟩
  refine ⟨lam n, fp, hlam0 n, s20Depth_lt F.ha₀ n, ?_, ?_,
    s20Threshold_pos F.ha₀ hagap hacoll haout hT₀ hamin (hlam0 n), ?_⟩
  · intro x
    change lam n ≤ S20.discount ξ (f n) x ∧ S20.discount ξ (f n) x ≤ F.w₀ x
    rw [hdisc]
    exact hwb n x
  · intro x hx
    change S20.discount ξ (f n) x = lam n
    rw [hdisc]
    exact hwT n hx
  · change S20.LocalChronologicalContract F.E F.D (S20.discount ξ (f n)) (f n) F.U (s20W d)
      cA (s20Threshold F.a₀ F.agap F.acoll F.aout T₀ amin (lam n)) ε
    rw [hdisc]
    exact hn

#print axioms exists_fixed_depth_contractR

end PositiveQMetric
