(** MK2, Corollary 3.17. Curvature and reach of a class-two
    graph over a finite or infinite closed ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear BilinearNegation GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric
  NormMetricScaleContinuity LocalUniquenessExample EuclideanBlockLinearMaps EuclideanHomOperator FiniteCoordinates
  RealMetricBackground SegmentAverage NormRegularity NormClassZeroWhole NormDifferentialUP
  NormLinearDomainLaws NormedCurveDerivativeUP CurveVariationUP NormalConeUP TangentConeUP
  InnerNearestUP RelativeClassUP.
From Federer1959 Require Import NearestPointDisplacements ReachDefinition.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import PositiveCosineZero BendingCurves BendingParameterChange ShapeOperatorContraction.
From MK2 Require Import ReachCompactPaths ReachDerivativeFields ReachGraphCharts ReachGraphCurvature
  ReachBallGeometry ReachGraphDomain ReachClosedGraphJets ReachShortestGraph ReachClampedGraphPath ReachGeodesicContradiction
  ReachShortestGraphEquation ReachGraphKinematics ReachBendingScale ReachWholeGraph.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachOfGraph.
Variables (R : realType) (m q : nat).
Local Notation U := (real_line_metric R).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation H := (Hom V W).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation PX := (@euclidean_inner_product R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NX := (inner_norm hX).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation GH := (@euclidean_operator_norm_is_norm R m q).
Local Notation NH := (@euclidean_operator_norm R m q).
Local Notation VM := (real_norm_metric_space GV).
Local Notation E := (inner_metric_space hX).
Local Notation S := (fun z:R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation j := (@euclidean_last_injection_map R m q).
Local Notation p := (@euclidean_first_block_map R m q).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation Diota := (@mk2_graph_differential R m q).
Local Notation I := (`[0,1] : set U).
Local Notation Dc := (@mk2_interval_curve_derivative R (m+q) 0 1).
Local Notation Tan M z := (norm_tangent_cone NX M z).
Local Notation form := (@is_local_second_fundamental_form R (m+q)).
Local Notation pi := (@mk2_pi R).

(** The norm of the second fundamental form at a closed-base
    point is read off its local ambient graph, including at a
    finite boundary. *)
Definition mk2_closed_graph_curvature_values (A : set V) (f : V->W) : set (\bar R) :=
  [set k | exists x (B:set V) F D K b,
    A x /\ B x /\ mk2_closed_graph_extension A B f F D K /\
    form (Iota F @` B) (Iota F x) b /\
    k=mk2_second_fundamental_form_norm (Tan (Iota F @` B) (Iota F x)) b].

Local Lemma mk2_closed_graph_curvature_bound (A:set V) (f:V->W) Delta :
  0<=Delta ->
  (forall z D K, A z -> mk2_closed_graph_jet A f z D K ->
    forall v w, NW (K v w)<=Delta*(NV v*NV w)) ->
  (ereal_sup (mk2_closed_graph_curvature_values A f)<=Delta%:E)%E.
Proof.
move=> hDelta hK.
apply: ge_ereal_sup=> k [x [B [F [D [K [b [hx [hxB [hExt [hB ->]]]]]]]]]].
have hM := @mk2_graph_submanifold R m q B F 2%N hExt.1.
apply: (@mk2_graph_second_fundamental_norm R m q B F D x (K x) b Delta
  hM hxB hExt.2.2.2.1 (hExt.2.2.2.2.1 x hxB) hB hDelta).
have hJetX : mk2_closed_graph_jet A f x (D x) (K x) by exists B,F,D,K.
move=> v w; rewrite [NV v*NV w]mulrC.
exact (hK x (D x) (K x) hx hJetX w v).
Qed.

Local Lemma mk2_nearest_on_closed_graph (c : V) (r : \bar R) (f:V->W) gamma Delta :
  let A := mk2_graph_closed_base c r in
  let O := mk2_graph_open_base c r in
  let M : set E := Iota f @` A in
  @norm_class_relative R V W NV NW GV GW A A f 2%N ->
  0<gamma<1 -> 0<Delta ->
  (forall z D K, A z -> mk2_closed_graph_jet A f z D K ->
    (forall v, NW (D v)<=gamma*NV v) /\
    (forall v w, NW (K v w)<=Delta*(NV v*NV w))) ->
  forall rho (y : E) a, 0<rho<=Delta^-1 ->
    (((NV (a-c)+pi*rho)%R)%:E<=r)%E ->
    is_inner_nearest hX y M (Iota f a) -> NX (y-Iota f a)<rho ->
    federer1959_unique_nearest M y (Iota f a).
Proof.
move=> A O M hRel /andP [hg hg1] hDelta hJet rho y a /andP [hR hRDelta] hMarg ha hDist.
have hdPI : 0<pi*rho.
  have hPi2 := @mk2_two_sqrt_two_lt_pi R.
  have hRoot : 0<=Num.sqrt (2:R) by rewrite sqrtr_ge0.
  have h0 : 0<=2*Num.sqrt (2:R) by rewrite mulr_ge0 ?ler0n.
  exact: mulr_gt0 (le_lt_trans h0 hPi2) hR.
have hA : A a := (@mk2_graph_nearest_margin R m c a r rho a hMarg).1
  (ltW (ltac:(by rewrite subrr inner_norm0) : NV (a-a)<pi*rho)).
have hO : O a := (@mk2_graph_nearest_margin R m c a r rho a hMarg).2
  (ltac:(by rewrite subrr inner_norm0) : NV (a-a)<pi*rho).
have hOA : O `<=` A by move=> z hz; exact: ltW hz.
split; first exact ha.
move=> z hNearZ.
have [b hb hzE] := inner_nearest_member_law hNearZ.
subst z.
apply/eqP; apply: contraT=> hBA.
have hBAb : b!=a.
  by apply: contra hBA=> /eqP ->.
have hClose := inner_nearest_minimal_law hNearZ (inner_nearest_member_law ha).
have [nu [hNu [hNor [hBad hBnear]]]] := @mk2_nearest_graph_competitor_geometry R m q A O f a b y rho
  hA hb (ltac:(by rewrite eq_sym) : Iota f a!=Iota f b) hOA ha hClose hDist.
have hFC := @mk2_graph_base_interior_class R m q c r f 2%N hRel.
have [D [hDC hD]] := @mk2_graph_operator_derivative_field R m q O f 1%N hFC.
have [K [hK hKC]] := @mk2_class_directional_fields R V H NV NH GV GH O D 0%N hDC.
have hBnd z (hz:O z) := hJet z (D z) (K z) (hOA _ hz)
  (@mk2_graph_interior_jet R m q c r f D K z hRel hz hD hK).
have hDSize z (hz:O z) := (hBnd z hz).1.
have hKSize z (hz:O z) := (hBnd z hz).2.
have [d [beta [hd [hdR [hBeta0 [hBeta1 [hBeta [hLen [hBetaG hMin]]]]]]]]] :=
  @mk2_shortest_graph_path R m q f D a b c r rho gamma hRel hMarg hR (ltW hg) hg1 hBAb hBnear hD hDSize.
pose J := [set x:V | NV (x-a)<pi*rho].
pose B := [set x:V | NV (x-a)<=pi*rho].
pose Q : set E := Iota f @` B.
pose u t := p (beta (segment_clamp t)).
pose path t : E := Iota f (u t).
have hJO : J `<=` O by move=> z hz; exact: (@mk2_graph_nearest_margin R m c a r rho z hMarg).2 hz.
have [hu0 [hu1 [huL [huN [hPath hPathLen]]]]] :=
  @mk2_clamped_shortest_graph_path R m q f a b Q beta d (ltW hd) hBeta hBeta0 hBeta1
    (fun t ht=>(hBetaG t ht).2.2) hMin.
have hPath0 : path 0=Iota f a := congr1 (Iota f) hu0.
have hPath1 : path 1=Iota f b := congr1 (Iota f) hu1.
have hPathMin L (g : U->E) (hL : 0<=L) (hg0 : mk2_compact_path_family Q L g)
    (hp0 : g 0=path 0) (hp1 : g 1=path 1) : d<=fine (curve_variation g 0 1).
  exact (hMin L g hL hg0 (etrans hp0 hPath0) (etrans hp1 hPath1)).
have huO t : O (u t) := hJO _ (le_lt_trans (huN t) hdR).
have huC : norm_class GS GV setT u 0%N.
  apply/(@norm_class_zeroP R R^o V S NV GS GV).
  refine (@norm_continuous_whole_class_zero R R^o V S NV GS GV u _)=> t.
  have hCont : continuous (u : U->VM) :=
    @metric_fixed_lipschitz_continuous R U VM u d (ltW hd) huL.
  exact: continuous_comp (@scalar_norm_to_line_continuous R t) (hCont t).
have [v [acc [C [hC [hvL [hvC [haC hEq]]]]]]] :=
  @mk2_shortest_graph_classical_equation R m q O f D K a (pi*rho) d gamma Delta u
    (ltW hd) hdR (ltW hg) (ltW hDelta) hJO hDC hD hK
    (fun x hx=>hDSize x (hJO x hx)) (fun x hx=>hKSize x (hJO x hx))
    huN huL hPath hPathLen hPathMin.
have [hClass [hRates hTan]] := @mk2_closed_shortest_graph_kinematics R m q O Q f D K u v acc d C Delta
  hFC hDC hD hK (fun i=>hKC (e i)) hKSize (ltW hd) hC (ltW hDelta)
  huO huC huL hvL hvC haC hEq hPath hPathLen.
have hz0 : I 0 by change (is_true ((0:R)<=(0:R)<=(1:R))); rewrite lexx ler01.
have hV0 : Tan (Iota f @` O) (path 0) (Dc path 0) := hTan 0 hz0.
rewrite hPath0 in hV0.
have hT := @mk2_graph_tangent R m q O f a (D a) (hD a hO).
have hVneg : Tan (Iota f @` O) (Iota f a) (-Dc path 0).
  have [w _ hw] : range (Diota (D a)) (Dc path 0) by rewrite -hT.
  rewrite hT; exists (-w); first exact Logic.I.
  have hNeg : Diota (D a) (-w)= -Diota (D a) w := linearN (hom_as_linear (Diota (D a))) w.
  by rewrite hNeg hw.
have hOrth : PX (Dc path 0) nu=0.
  have h1 := hNor _ hV0.
  have h2 := hNor _ hVneg.
  change (is_true (PX (rho*:nu) (Dc path 0)<=0)) in h1.
  change (is_true (PX (rho*:nu) (-Dc path 0)<=0)) in h2.
  rewrite (bilZl (inner_bilinear hX)) in h1.
  rewrite (bilZl (inner_bilinear hX)) (bilNr (inner_bilinear hX)) in h2.
  have hLe : PX nu (Dc path 0)<=0 by rewrite -(ler_pM2l hR) mulr0.
  have hGe : 0<=PX nu (Dc path 0) by rewrite -oppr_le0 -(ler_pM2l hR) mulr0.
  by rewrite (inner_symmetric hX (Dc path 0) nu); apply/eqP; rewrite eq_le hLe hGe.
have hInv : Delta<=rho^-1.
  have hMul : rho*Delta<=1 by move: hRDelta; rewrite -div1r ler_pdivlMr.
  by rewrite -div1r ler_pdivlMr // [Delta*rho]mulrC.
(* The arclength parametrisation [ [0,d] \ni t |-> path(t/d) ] of the
   shortest path, translated to start at 0, has unit speed and
   acceleration at most Delta <= 1/rho; apply (1) to it with L = d. *)
have kdI : 0<d^-1 by rewrite invr_gt0.
have kdI2 : 0<=d^-1*d^-1 by rewrite mulr_ge0 ?ltW.
have kMap zz (kz : (`[0,d]:set U) zz) : I (d^-1*zz+0).
  have /andP [kz0 kz1] : 0<=zz<=d := kz.
  change (0<=d^-1*zz+0<=1).
  rewrite addr0; apply/andP; split; first exact: mulr_ge0 (ltW kdI) kz0.
  by rewrite mulrC ler_pdivrMr // mul1r.
have [kc kDer] := @mk2_bending_affine_parameter_fields R (m+q) 0 1 0 d 0 d^-1 path ltr01 hd hClass kMap.
pose arc (zz:U) := path (d^-1*zz+0)-path 0.
have kFD zz (kz : (`[0,d]:set U) zz) :
    NX (@mk2_interval_curve_derivative R (m+q) 0 d arc zz) = 1 /\
    NX (@mk2_interval_curve_derivative R (m+q) 0 d (@mk2_interval_curve_derivative R (m+q) 0 d arc) zz) <= rho^-1.
  have [k1 k2] := kDer zz kz.
  have [kV kA] := hRates _ (kMap zz kz).
  rewrite k1 k2 !(real_seminorm_scale (inner_norm_real_norm hX).1).
  rewrite (ger0_norm (ltW kdI)) (ger0_norm kdI2) kV mulVf ?gt_eqF //; split=> //.
  apply: le_trans (ler_wpM2l kdI2 kA) _.
  have kE : d^-1*d^-1*(Delta*d^+2) = Delta by field; rewrite gt_eqF.
  by rewrite kE; exact: hInv.
have kd0 : (`[0,d]:set U) 0 by change (is_true ((0:R)<=0<=d)); rewrite lexx ltW.
have kdd : (`[0,d]:set U) d by change (is_true ((0:R)<=d<=d)); rewrite lexx ltW.
have kOrth : PX (@mk2_interval_curve_derivative R (m+q) 0 d arc 0) nu = 0.
  rewrite (kDer 0 kd0).1 mulr0 addr0 (bilZl (inner_bilinear hX)).
  by rewrite hOrth scaler0.
have kOut := @mk2_3_17_bending_unit_speed R (m+q) arc nu d rho hd hR (ltW hdR) kc kFD hNu kOrth d kdd.
exfalso; apply: kOut.
have kF0 : arc 0 = 0 by rewrite /arc mulr0 addr0 subrr.
have kFd : arc d = Iota f b - Iota f a by rewrite /arc mulVf ?gt_eqF // addr0 hPath1 hPath0.
have kId : rho*:nu - (Iota f b - Iota f a) = Iota f a + rho*:nu - Iota f b.
  by rewrite opprB addrCA addrA.
rewrite kF0 kFd add0r ballEmdist /= inner_metric_distanceE kId.
by move: hBad; rewrite ballEmdist /= inner_metric_distanceE.
Qed.

Theorem mk2_3_17_reach_of_graph (c : V) (r : \bar R) (f : V->W) (gamma Delta : R) :
  let A := mk2_graph_closed_base c r in
  let M : set E := Iota f @` A in
  (0<r)%E -> @norm_class_relative R V W NV NW GV GW A A f 2%N ->
  0<gamma<1 -> 0<Delta ->
  (forall z D K, A z -> mk2_closed_graph_jet A f z D K ->
    (forall v, NW (D v)<=gamma*NV v) /\
    (forall v w, NW (K v w)<=Delta*(NV v*NV w))) ->
  (ereal_sup (mk2_closed_graph_curvature_values A f)<=Delta%:E)%E /\
  (forall rho (y:E) a, 0<rho<=Delta^-1 -> ((pi*rho)%:E<=r)%E ->
    (federer1959_distance M y<rho%:E)%E ->
    is_inner_nearest hX y M (Iota f a) -> (((NV (a-c)+pi*rho)%R)%:E<=r)%E ->
    federer1959_unique_nearest M y (Iota f a)) /\
  (r=+oo%E -> ((Delta^-1)%:E<=federer1959_reach M)%E).
Proof.
move=> A M hr hRel hG hDelta hJ.
split.
- exact: (@mk2_closed_graph_curvature_bound A f Delta (ltW hDelta) (fun z D K hz hJet=>(hJ z D K hz hJet).2)).
split.
- move=> rho y a hR hPi hDist ha hA.
  have hEq := (@federer1959_distance_nearest R (m+q) M y (Iota f a) (inner_nearest_member_law ha)).2 ha.
  rewrite hEq lte_fin in hDist.
  exact: (@mk2_nearest_on_closed_graph c r f gamma Delta hRel hG hDelta hJ rho y a hR hA ha hDist).
- move=> hR.
  have hA : A = setT.
    by apply/seteqP; split=> // z _; change (is_true ((NV (z-c))%:E<=r)%E); rewrite hR leey.
  have hO : mk2_graph_open_base c r = setT.
    by apply/seteqP; split=> // z _; change (is_true ((NV (z-c))%:E<r)%E); rewrite hR ltry.
  have hC := @mk2_graph_base_interior_class R m q c r f 2%N hRel.
  rewrite hO in hC.
  have hM : M=Iota f @` setT by rewrite /M hA.
  rewrite hM; apply: (@mk2_whole_graph_reach_lower R m q f Delta^-1 (norm_class_lower (leq0n _) hC)).
  move=> y a ha hClose.
  rewrite -hM in ha *.
  have hDInv : 0<Delta^-1 by rewrite invr_gt0.
  have hMargin : (((NV (a-c)+pi*Delta^-1)%R)%:E<=r)%E by rewrite hR leey.
  exact: (@mk2_nearest_on_closed_graph c r f gamma Delta hRel hG hDelta hJ Delta^-1 y a
    (ltac:(by rewrite hDInv lexx)) hMargin ha hClose).
Qed.
End ReachOfGraph.
