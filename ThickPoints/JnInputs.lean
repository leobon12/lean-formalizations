import ThickPoints.DaCube
import ThickPoints.DaMain
import ThickPoints.DbMain
import ThickPoints.DcFinal
import ThickPoints.DdMain
import ThickPoints.DeFinal
import ThickPoints.DfMain
import ThickPoints.DgBalls
import ThickPoints.DgMain
import ThickPoints.GaMain
import ThickPoints.GbMain
import ThickPoints.GcGauss
import ThickPoints.GcMain
import ThickPoints.GdMain
import ThickPoints.GeCut
import ThickPoints.GeMain
import ThickPoints.GfMain
import ThickPoints.HaChoice
import ThickPoints.HaGauss
import ThickPoints.HaZero
import ThickPoints.HbMain
import ThickPoints.HcMain
import ThickPoints.HdMain
import ThickPoints.LaMain
import ThickPoints.LbGeo
import ThickPoints.LbIns
import ThickPoints.LcMain
import ThickPoints.LdMain
import ThickPoints.LeMain
import ThickPoints.LfLength
import ThickPoints.LfOrder
import ThickPoints.LgMain
import ThickPoints.LhMain
import ThickPoints.LhPotential
import ThickPoints.LiMain
import ThickPoints.MaMain
import ThickPoints.MbMain
import ThickPoints.McMain
import ThickPoints.MdCore
import ThickPoints.MeMain
import ThickPoints.MgBands
import ThickPoints.MgKolmMain
import ThickPoints.MgMain
import ThickPoints.MgOrder
import ThickPoints.NaMain
import ThickPoints.NbMain
import ThickPoints.NcAs
import ThickPoints.NcMain
import ThickPoints.NdMain
import ThickPoints.NeMain
import ThickPoints.NfMain
import ThickPoints.NgMain
import ThickPoints.NhMain
import ThickPoints.NiColour
import ThickPoints.NiMain
import ThickPoints.NjMain
import ThickPoints.NkMain
import ThickPoints.OaMain
import ThickPoints.ObMain
import ThickPoints.OcMain
import ThickPoints.OdDefs
import ThickPoints.OdMain
import ThickPoints.OeMain
import ThickPoints.OfMain
import ThickPoints.OfSmooth
import ThickPoints.OgMain
import ThickPoints.OhMain
import ThickPoints.OiMain
import ThickPoints.OjMain
import ThickPoints.OjSlope
import ThickPoints.OkMain
import ThickPoints.OlMain
import ThickPoints.OmMain
import ThickPoints.OnMain
import ThickPoints.OoFixed
import ThickPoints.OoMain
import ThickPoints.OpMain
import ThickPoints.OqMain
import ThickPoints.OrMain
import ThickPoints.OrOutcome
import ThickPoints.OrPieces
import ThickPoints.OsAnnulus
import ThickPoints.OsMain
import ThickPoints.OtMain
import ThickPoints.OuChaos
import ThickPoints.OuMain
import ThickPoints.PaContinua
import ThickPoints.PaErrors
import ThickPoints.PbConcat
import ThickPoints.PbGlue
import ThickPoints.PbMain
import ThickPoints.PdCore
import ThickPoints.PeMain
import ThickPoints.PfMain
import ThickPoints.PgMain
import ThickPoints.PhBox
import ThickPoints.PhTopology
import ThickPoints.PiMain
import ThickPoints.PjMain
import ThickPoints.QaMain
import ThickPoints.QbMain
import ThickPoints.QcMain
import ThickPoints.QdLaw
import ThickPoints.QdSmall
import ThickPoints.QdSum
import ThickPoints.QeMain
import ThickPoints.QfMain
import ThickPoints.QgMain
import ThickPoints.QhSkel
import ThickPoints.QiMain
import ThickPoints.QjMain
import ThickPoints.QkFinal
import ThickPoints.QlMain
import ThickPoints.QqTrace
import ThickPoints.SkelRT1
import ThickPoints.SkelRT2
import ThickPoints.SkelRT3
import ThickPoints.SkelRT4
import ThickPoints.SkelRT5
import ThickPoints.SkelRT6
import ThickPoints.SkelRT7
import ThickPoints.SkelRT8
import ThickPoints.SkelX

/-!
# The steps of the proof, each without a hypothesis

`theorem Jn.X : RTk.StX` for every step `X` of the proof, in the order of dependence: the arguments of a proof are the steps it uses. The statements are the definitions `StX` in `SkelRT1` … `SkelRT8` and `SkelX`.
The step M13 of Sections 12 to 14 is `M13w`, with the error `C η √η` (see `QkDefs.lean`).
-/

set_option autoImplicit false
open Set Topology

namespace ThickPoints.Jn

/-! ### Dimension theory (words of `Da`, `Db`, `Dc`, `SkelRT5`) -/

theorem C1 : Da.StConnected := Da.stConnected
theorem C2 : Da.StCube := Da.stCube
theorem C3 : Db.StC3 := Db.stC3
theorem C4 : Db.StC4 := Db.stC4
theorem C5 : Dc.StSlices := Dc.stSlices
theorem D1a : RT5.StD1a := fun Y _ _ A hA h0 hY m U hU hc => Db.stC3Basis Y A hA (fun n => hasSmallInductiveDimensionLT_one_iff.2 (h0 n)) hY m U hU hc
theorem D1b : RT5.StD1b := by
  intro d j hj K hK ht T hT
  refine Dc.stSlices hj (S := ⋃ n, K n) (fun J q hJ => ?_) hT
  have hP : IsClosed {x : RT5.Sp d | ∀ i ∈ J, x i = q i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun i _ => isClosed_eq (EuclideanSpace.proj i).continuous continuous_const
  refine ⟨fun p => K p.unpair.1 ∩ {x | ∀ i ∈ J, x i = q i} ∩ Metric.closedBall 0 p.unpair.2,
    fun p => ⟨(isCompact_closedBall _ _).inter_left ((hK _).inter hP), fun t h1 h2 => ht _ J q hJ t (h1.trans inter_subset_left) h2⟩, ?_⟩
  rintro x ⟨hx, hx'⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
  exact mem_iUnion.2 ⟨Nat.pair n m, by simpa using ⟨⟨hn, hx'⟩, hm⟩⟩
theorem D2 : RT5.StD2 := fun X _ _ S C h1 h2 h3 => Da.stConnectedSubset X S C h1 h2 h3
theorem D7 : RT5.StD7 := fun k => Da.stCube k
theorem D3 : RT5.StD3 := Dd.main_D3
theorem D4 : RT5.StD4 := De.main_D4
theorem D5 : RT5.StD5 := Df.main_D5
theorem D6 : RT5.StD6 := Df.main_D6
theorem D8 : RT5.StD8 := Dg.main_D8
theorem D9 : RT5.StD9 := Dg.main_D9

/-! ### Sections 2 and 3: the bands and the field -/

theorem F1 : RT1.StF1 := Na.main_F1
theorem F4 : RT1.StF4 := Ni.main_F4
theorem F6 : RT1.StF6 := Nd.main_F6
theorem F6seq : RT1.StF6seq := Nd.main_F6seq
theorem F7 : RT1.StF7 := Nb.main_F7
theorem F8 : RT1.StF8 := Nc.F8_of F1 F7
theorem F8as : RT1.StF8as := Nc.F8as_of_F8 F8
theorem F9a : RT1.StF9a := Ne.main_F9a
theorem F9b : RT1.StF9b := Nf.main_F9b
theorem F10a : RT1.StF10a := Ng.main_F10a F8as F9b
theorem F10b : RT1.StF10b := Ng.main_F10b F8as F9b
theorem D10 : RT5.StD10 := Ng.main_D10 F8as F9b
theorem D18p : RT5.StD18p := Nb.main_D18p

/-! ### Section 10: path lengths and their exponents, and the slope from them -/

theorem L1 : RT6.StL1 := La.main_L1
theorem L2a : RT6.StL2a := Lb.main_L2a
theorem L2 : RT6.StL2 := Lb.main_L2
theorem L3a : RT6.StL3a := Lc.main_L3a
theorem L3b : RT6.StL3b := Ld.main_L3b
theorem L3 : RT6.StL3 := Le.main_L3
theorem L4 : RT6.StL4 := Lh.main_L4
theorem L5a : RT6.StL5a := Lf.main_L5a
theorem L5b : RT6.StL5b := Lh.main_L5b
theorem L6 : RT6.StL6 := Oe.main_L6 F9b
theorem L7a : RT6.StL7a := Lf.main_L7a
theorem L7b : RT6.StL7b := Lg.main_L7b
theorem L9 : RT6.StL9 := Li.main_L9
theorem L8a : RT6.StL8a := Of.main_L8a F9b
theorem S1 : X.StS1 := Nh.main_S1 L8a F8as
theorem S2 : X.StS2 := Nh.main_S2 L8a F8as
theorem S3 : X.StS3 := Ni.main_S3
theorem S4 : X.StS4 := Nj.main_S4 F8as
theorem S5 : X.StS5 := Nj.main_S5 S2 F10a
theorem S6 : X.StS6 := Nk.main_S6 S1
theorem L8b : RT6.StL8b := Of.main_L8b F9b F8as
theorem L8bPlane : RT6.StL8bPlane := Of.main_L8bPlane F9b F8as
theorem L8c : RT6.StL8c := Og.main_L8c_of L6
theorem L8d : RT6.StL8d := Oh.main_L8d L8a L8c
theorem L8e : RT6.StL8e := Oh.main_L8e L8a L8c L8a L8c

/-! ### Section 4: the slope is positive for `d ≥ 3` -/

theorem G1 : RT2.StG1 := Ga.main_G1
theorem G2 : RT2.StG2 := Gb.main_G2
theorem G3 : RT2.StG3 := Gc.main_G3
theorem G4 : RT2.StG4 := Gc.main_G4
theorem G5 : RT2.StG5 := fun d f Q l R hl hR hf => by
  obtain h := Gd.main_G5 d f Q l R hl hR ⟨hf.1, hf.2, hf.3⟩
  exact fun a b c => ⟨(h a b c).1, (h a b c).2.1, ⟨(h a b c).2.2.1, (h a b c).2.2.2, (h a b c).2.2.3⟩⟩
theorem G6 : RT2.StG6 := fun d C₀ N₁ =>
  let ⟨C, hC, h⟩ := Ge.main_G6 d C₀ N₁
  ⟨C, hC, fun J _ χ c f l R hl hR hχ hf => h J χ c f l R hl hR ⟨hχ.1, hχ.2, hχ.3, hχ.4, hχ.5, hχ.6⟩ ⟨hf.1, hf.2, hf.3⟩⟩
theorem G6b : RT2.StG6b := fun d =>
  let ⟨C₀, N₁, h⟩ := Ge.main_G6b d
  ⟨C₀, N₁, fun r l₀ hr h0 h1 => let ⟨J, hJ, h'⟩ := h r l₀ hr h0 h1
    ⟨J, hJ, fun l hl => let ⟨χ, c, hχ, hc⟩ := h' l hl; ⟨χ, c, ⟨hχ.1, hχ.2, hχ.3, hχ.4, hχ.5, hχ.6⟩, hc⟩⟩⟩
theorem G7 : RT2.StG7 := Gf.main_G7
theorem G8 : RT2.StG8 := Ok.main_G8
theorem G9 : RT2.StG9 := Ol.main_G9
theorem G10 : RT2.StG10 := Om.G10_of G8 G9
theorem G11 : RT2.StG11 := On.main_G11 G10
theorem G12 : RT2.StG12 := On.G12_of_G11 G11

/-! ### Sections 5 and 6: routes and chains at large `ξ` -/

theorem E0a : RT3.StE0a := Of.main_E0a
theorem E0b : RT3.StE0b := Of.main_E0b
theorem E1 : RT3.StE1 := Oa.main_E1
theorem E2 : RT3.StE2 := Oa.main_E2
theorem E3a : RT3.StE3a := Ob.main_E3a_of E2
theorem E3b : RT3.StE3b := Oc.main_E3b E3a
theorem E4 : RT3.StE4 := Od.main_E4
theorem E5 : RT3.StE5 := Od.main_E5
theorem E6 : RT3.StE6 := Od.main_E6_of E3b
theorem E6b : RT3.StE6b := Od.main_E6b_of_E6 E6

/-! ### Section 7: the critical curves, the package for the field, the threshold -/

theorem P1 : RT4.StP1 := Pa.main_P1
theorem P2a : RT4.StP2a := Pb.main_P2a
theorem P2b : RT4.StP2b := Pb.main_P2b
theorem P2c : RT4.StP2c := Pb.main_P2c
theorem P4a : RT4.StP4a := Pd.main_P4a_of P1 P2a
theorem P4b : RT4.StP4b := Pe.main_P4b_of P1 P4a
theorem P5 : RT4.StP5 := Pf.main_P5_of P1 P2b P2c P4b
theorem P6 : RT4.StP6 := Pg.main_P6
theorem P7a : RT4.StP7a := Ph.main_P7a
theorem P7b : RT4.StP7b := Ph.main_P7b
theorem P8 : RT4.StP8 := Pi.main_P8
theorem P9 : RT4.StP9 := Pi.main_P9
theorem P10 : RT4.StP10 := Pj.main_P10
theorem P11 : RT4.StP11 := Pa.main_P11
theorem P13 : RT4.StP13 := Oi.main_P13 S1 S5 E6b F8as F9b L8a
theorem P14 : RT4.StP14 := Oj.main_P14 P13
theorem P15 : RT4.StP15 := Oj.main_P15 S1
theorem P16 : RT4.StP16 := Of.main_P16 F9b F8as
theorem P17 : RT4.StP17 := Nk.main_P17 S1
theorem P18 : RT4.StP18 := Oj.main_P18 S1 S3 S5 S6 L8bPlane

/-! ### Sections 8 and 9: dimensions, endpoint strengths, chaos -/

theorem D11a : RT5.StD11a := Oo.main_D11a
theorem D11 : RT5.StD11 := Oo.main_D11
theorem D12 : RT5.StD12 := Oo.main_D12
theorem D13a : RT5.StD13a := Op.main_D13a
theorem D14 : RT5.StD14 := Op.main_D14 D10 D12
theorem D15a : RT5.StD15a := Oq.main_D15a F10b
theorem D15b : RT5.StD15b := Or.main_D15b
theorem D15 : RT5.StD15 := Or.main_D15 D15a S1 S5 G12 P14 P18
theorem D17 : RT5.StD17 := Or.main_D17
theorem D18a : RT5.StD18a := Os.main_D18a
theorem D18b : RT5.StD18b := Os.main_D18b_of S1 G12 P14 E6b F9b
theorem D18 : RT5.StD18 := Ot.main_D18 S1 G12 P14 S2 D18b
theorem D18c : RT5.StD18c := Ot.main_D18c S1 G12 P14 S2 D18b
theorem D19a : RT5.StD19a := Ou.main_D19a
theorem D19 : RT5.StD19 := Ou.main_D19 D11 S1 G12 P13

/-! ### Section 11: graphs in thick sets -/

theorem H0 : RT7.StH0 := Ha.main_H0
theorem H1 : RT7.StH1 := Hb.main_StH1
theorem H2 : RT7.StH2 := Hc.main_H2
theorem H3 : RT7.StH3 := Ha.main_H3
theorem H4 : RT7.StH4 := Ha.main_H4
theorem H5 : RT7.StH5 := Hd.main_H5
theorem H6 : RT7.StH6 := Mg.Kol.stH6
theorem H7 : RT7.StH7 := Ma.main_H7
theorem H8 : RT7.StH8 := Mb.main_H8_of H3
theorem H9 : RT7.StH9 := Mc.main_H9 H4 H6 H7 H8
theorem H10 : RT7.StH10 := Md.main_H10_of H2
theorem H11a : RT7.StH11a := Me.main_H11a
theorem H11 : RT7.StH11 := Mg.main_H11
theorem H12 : RT7.StH12 := Mg.main_H12_of H9 H10 H11
theorem H13 : RT7.StH13 := Mg.main_H13_of H12
theorem H14 : RT7.StH14 := Mg.main_H14_of H12

/-! ### Sections 12 to 14 -/

theorem M1 : RT8.StM1 := Qa.main_M1
theorem M2 : RT8.StM2 := Qb.main_M2
theorem M3 : RT8.StM3 := Qc.main_M3
theorem M4 : RT8.StM4 := fun n Ω _ P _ ξ hξ => Qd.main_M4 n Ω P ξ fun l => ⟨(hξ l).1, (hξ l).2⟩
theorem M5 : RT8.StM5 := Qd.main_M5
theorem M6 : RT8.StM6 := Qd.main_M6
theorem M7 : RT8.StM7 := Qh.main_M7_skel
theorem M8 : RT8.StM8 := Qe.main_M8
theorem M9 : RT8.StM9 := Qi.main_M9
theorem M10 : RT8.StM10 := Qj.main_M10
theorem M11 : RT8.StM11 := Qg.main_M11
theorem M12 : RT8.StM12 := Qf.main_M12
theorem M14 : RT8.StM14 := Ql.main_M14
theorem M13w : Qk.StM13w := Qk.main_M13w
theorem M15 : RT8.StM15 := Qk.main_M15
theorem M16 : RT8.StM16 := Qn.main_M16_of M9 M10 M15
theorem M17 : RT8.StM17 := Qo.main_M17 M16
theorem M18 : RT8.StM18 := Qp.main_M18 M17
theorem M19 : RT8.StM19 := Qq.main_M19
theorem M20 : RT8.StM20 := Qq.main_M20 M18

end ThickPoints.Jn
