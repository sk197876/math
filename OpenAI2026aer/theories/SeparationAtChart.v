(** OpenAI (2026), Proposition 4.3. Application of
    the descent on the given physical chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate InwardHigher ChartVariation.
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex CoveringFamilyUP.

From OpenAI2026aer Require Import InwardSignedCentre ContactInterior
  ContactCombination ContactFarHeight InwardSignedWeight NearHitRates
  SeparationGroups SeparationScale HeightCoordinates ConfigurationFibre.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealPower.
From mathcomp Require Import finmap cardinality.

From Federer Require Import EuclideanBallVolume RealExponentialLaws
  NormOperatorNormUP ContinuousOperatorUP InnerNormInequalities MeasureRestriction
  EuclideanRectangularAdjoint NormDifferentialLocal.
From OpenAI2026aer Require Import
  ChartCoordinates SelectionLaws FixedChartConfiguration DilationRoom
  BaseDilation DilationMetric GaussianCoordinates GaussianBalance HorizontalScaling
  ContactBad ContactMassOrder ContactCellLaw ContactCellInterior ContactSmallTest
  ContactSmallThreshold ContactSmallScaled ContactInteriorUniform ContactMetric
  TotalVariation MassVariation InwardSelection
  SeparationPhysical SeparationPlan SeparationPlanApplication SeparationGeometry
  SeparationRooms SeparationChartLists SeparationBottomRule SeparationPatchScale
  SeparationScalarSupply SeparationAllowance SeparationDepth SeparationEnvelope
  SeparationTransportRule SeparationChartScales SeparationSchedule
  SeparationCoordinateTransport SeparationIsomorphism SeparationDilation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationAtChart.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation Z0 := (R_n R (n-m)%N).
Local Notation hZ := (@euclidean_inner_productP R (n-m)%N).
Local Notation BZ := (@euclidean_inner_product R (n-m)%N).
Local Notation NZ := (inner_norm hZ).
Local Notation ZV := (Hom Z0 E).
Local Notation oz := (@euclidean_operator_norm R (n-m)%N n).
Local Notation gz := (@euclidean_operator_norm_is_norm R (n-m)%N n).
Local Notation adj := (@euclidean_rectangular_adjoint R (n-m)%N n).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).



Local Notation cb := (@metric_closed_ball R Y).
Local Notation ob := (@metric_open_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).



Local Notation laws := (@RealExponential.laws R).
Local Notation d0 := (n-m)%N.
Local Notation vol := (@euclidean_unit_ball_volume R m).
Local Notation h0 := ((1:R)/128).
Local Notation gs := (@euclidean_rectangular_adjoint R m n).
Variables (curved : bool) (j q : nat) (qp : (0 < q)%N)
  (k kappa P0 Cmaj delta C t0 : R).
Variables (A0 L t1 C1 tc : R) (Cp Cb : R -> R) (beta : R)
  (D1 N0 J1 H0 B2 B1 C2 t2 : R).
Local Notation B0 := (C2*(k*4)).
Local Notation Cg := (@aer_gaussian_error_constant R m n k B0).
Local Notation J0 := (@aer_gaussian_transition_constant R n).
Local Notation curv := ((2:R)^+m*(1+2^+m*k^+2)).
Local Notation A1 := (curv+A0*((8+4*q%:R)*L)+1).
Local Notation low := (A0^-1*vol).
Local Notation loss := (@aer_inward_scalar_constant R m k A0 L).
Local Notation coeff := (1+loss*(1+q%:R)).
Local Notation As := (@aer_contact_small_loss R m coeff).
Local Notation A2 := (@aer_separation_patch_constant R m D1 C1).
Local Notation A3 := (Num.max 0 (Cb beta)).
Local Notation plan := (@aer_separation_plan R m d0 q D1 N0 J1 C A1 As Cg kappa J0 P0 H0).
Local Notation schedule := (@aer_separation_schedule R q.-1 H0 B2 B1 A2 A3 Cmaj N0 J1 k kappa).
Local Notation interior d := (@aer_contact_signed_interior R n m curved j d k kappa C t2).
Local Notation sep := (@aer_separation_scale R q.-1).
Local Notation env := (@aer_separation_envelope R J1).
Local Notation rb t := (@aer_separation_bottom R (sep t) t).
Local Notation depth := (@aer_separation_depth R N0).
Local Notation small := (@aer_contact_small_scales R m q A0 L t1 t2 D1 coeff).
Local Notation tol r t := (@aer_separation_tolerance R A2
  (sep t+@RealExponential.logarithm R r) t).

(** Source for [chart_bottom_depth]: blueprint ct:separated,
    the depth needed to keep the smaller balls in the chart. *)
Local Lemma chart_bottom_depth : 4*32*h0 <= 1.
Proof. by lra. Qed.

(** Source for [aer_separation_at_chart]: blueprint
    eq:ct:separated-estimate. The chart variations and
    the two energy measures are pulled back from the
    same compact set. Use the induction on multiplicity
    only in the estimate of the small balls. *)
Theorem aer_separation_at_chart :
  (m <= n)%N -> (2 <= j)%N -> 0 <= k -> 0 < kappa ->
  (curved = false -> k = 0) ->
  2 <= A0 -> 0 <= L -> 0 < C1 -> 1 <= C2 ->
  0 <= D1 -> 0 <= N0 -> 0 <= J1 -> 4* m%:R+1 <= J1 ->
  0 < delta -> delta <= 1/2 -> 2*(A0*vol)*4^+m*delta < low ->
  0 < beta -> beta < 1/2 -> m%:R*beta < 1 -> 0 < A2 ->
  aer_patch_count_law n m k A0 A0 L t1 ->
  aer_fixed_chart_law n m k A0 A0 d0 (2*k) h0 100 qp Cp Cb delta C1 tc ->
  (forall d, (0 < d < q)%N -> interior d) ->
  plan ->
  (forall t, t0 <= t -> schedule t /\ small t) ->
  (forall t, t0 <= t -> forall i u,
    (i <= 2*depth t+4)%N -> rb t/t^+4 <= u ->
    let e := D1*env t i u in
    [ /\ 0 <= e <= t1, e/low <= 1/4 & loss*e/low*(1+q%:R) <= 1/4 ]) ->
  (forall t, t0 <= t -> forall i u,
    (i <= 2*depth t+4)%N -> rb t/t^+4 <= u ->
    let e := (10:R)^+m*D1*env t i u in
    [ /\ 0 <= e <= t1, e/low <= 1/4, loss*e/low*(1+q%:R) <= 1/4 &
      2^+m*e <= Num.min tc 1 ]) ->
  (forall (A Q : set Y) (psi : T -> E) (M : T -> Hom T E) (j : nat) (k r : R),
    (2 <= j)%N -> 0 <= k -> 0 <= r -> k*r <= 1 ->
    is_inner_convex A -> Q `<=` A -> (forall z, Q z -> k*NT z <= 1/6) ->
    norm_class GT GN A psi j -> cls A psi j k ->
    aer_contact_interior_metric A psi k ->
    norm_class GT GO A M 1%N ->
    (forall z, A z -> has_norm_differential NT N A psi z (M z)) ->
    aer_base_metric_bounds A M Q r A0 A0) ->
  (forall (S W : set X) (A : set Y) (phi : E -> T) (psi : T -> E)
    (C : E -> Hom E T) (M : T -> (Hom T E)) (y : Y) (l k p : R) (I : (Hom T E)) (Z : set Y),
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  @is_euclidean_submanifold R n m 2 S ->
  open W -> norm_class GT GO A M 1%N ->
  (forall z, W z -> has_norm_differential N NT W phi z (C z)) ->
  (forall z, A z -> has_norm_differential NT N A psi z (M z)) ->
  0 < l -> l <= p -> 0 <= k -> compact Z -> aer_base_dilation y l @` Z `<=` A ->
  (forall v, N (I v) = NT v) ->
  (forall z, (aer_base_dilation y l @` Z) z -> forall v, NT v/2 <= N (M z v) /\ N (M z v) <= 2*NT v) ->
  (forall z, (aer_base_dilation y l @` Z) z -> forall v, N (M z v-I v) <= k*(4* p)*NT v) ->
  (forall z D, has_norm_differential NT (@euclidean_operator_norm R m n) A M z D ->
    forall v, (@euclidean_operator_norm R m n) (D v) <= k*NT v) ->
  let F := aer_base_dilation y l in let G := aer_base_inverse y l in
  exists E0 : T -> (Hom T E), aer_gaussian_chart S W (F @^-1` A) Z
    (G \o phi) (psi \o F) (fun u => l^-1 *: C u) (fun z => l *: M (F z)) E0
    (fun z => gs (E0 z)) l (C2*(k*(4* p)))) ->
  @aer_separation_physical R n m curved j q qp k kappa P0 Cmaj delta C t0.

Proof.
move=> mn jp kn kp flat a2 ln c1 c2 dn nn jn gain dp short overlap
  bp bh bm price patch cfg signed descend rates coarse fine0 metric horizontal.
move=> S U W A K phi psi tube Xi D V P rho p0 h y l t G DG a label
  surface geo chart ow oa convex image ck ka outer narrow reg high reference
  cg dg normal iso deriv var hn height lp l1 parent room late physical
  d b r Z1 F proj nu coord tilt cost far val0 mass majority split0.
have ap := lt_le_trans (ltr0n R 2) a2.
have cn := le_trans ler01 c2.
have [[[x4 big size xt] [poly bt bound b2] [bb bb1 cb0 nb]
    [step ct ratio] tiny] scales] := rates _ late.
have t1' : 1 <= t := le_trans (ler1n R 4) (le_trans x4 xt).
pose gamma := if curved then p0+h else 0.
have [gn gp kl kh [db scale small0]] :=
  @aer_separation_chart_scales R curved k kappa p0 h l t C2 kn flat lp parent hn tiny physical.
have bound0 := aer_contact_interior_reference_metric reference.
have [C0 [M0 [_ cm dc dm]]] := aer_chart_derivatives chart.
have bounds := metric A K psi M0 j k l jp kn (ltW lp) kl convex ka
  (fun z kz => narrow z (ka _ kz)) reg high bound0 cm dm.
have der z (az : A z) u v := (deriv z az u v).1.
have [DZ frame] := @aer_separation_normal_bounds R n m S W A phi psi C0 M0
  k chart dc dm kn reference narrow G DG curved flat image dg normal iso der.
have gauge : @aer_inward_normal_gauge R n m S A psi j k.
  by exists G,DG.
have cells := @aer_contact_cell_family_interior R n m k S A K phi psi M0 C0
  curved j q kappa C t2 h (5* p0) p0 hn outer high reference bound0 gauge signed.
pose map0 := aer_base_dilation y l.
pose back := aer_base_inverse y l.
pose Z : set Y := back @` K.
have [cz maps unit] := @aer_separation_transport_domain R m y l lp K ck room.
have inside : map0 @` Z `<=` K by rewrite /map0 /Z maps.
have sub := subset_trans inside ka.
have transfer T0 : measure_pushforward (back : Y -> Y) rho T0 = rho (map0 @` T0).
  by rewrite /measure_pushforward
    (@aer_separation_inverse_image R Y map0 back
      (@aer_base_dilationK R T y l lp) (@aer_base_inverseK R T y l lp)).
pose push := fun mu : set Y -> \bar R => measure_pushforward (back : Y -> Y) mu.
have [mm [rm [mh [rh tv]]]] := var.
have [[mt [rt _]] [[mc [rc _]] [[mf [rf _]] order]]] :=
  @aer_contact_far_height_laws R n m k S U tube Xi D curved V P
    W A K phi psi geo chart ck ka d0 W S Z1 DZ (2*k) frame q qp a r.
have ms := @aer_contact_total_measure R Y (push rho) (push tilt) (push cost)
  (@measure_pushforward_is_measure R Y Y back _ (aer_total_measure tv))
  (@measure_pushforward_is_measure R Y Y back _ mt)
  (@measure_pushforward_is_measure R Y Y back _ mc).
have depth0 := chart_bottom_depth.
have thin z (hz : (U `&` measure_support (@local_varifold_weight R n m U V)) z) :
    k*N (z-point S z) <= 1/16 :=
  le_trans (ler_wpM2l kn (height z hz.1 hz.2)) kh.
have base := @aer_separation_room R m n S U W A phi psi V d0 Z1 k tube
  M0 C0 j chart dc dm jp image convex reg high bound0 narrow G DG dg iso der
  y l h0 Z lp sub depth0 (fun _ => erefl) thin.
have restrict := @aer_separation_room_frame R m n S A psi d0 Z1 image
  y l Z lp sub curved W DZ (2*k) frame.
have rl := le_trans l1 (le_trans (ler1n R 2) a2).
have [initial carry provide] := @aer_separation_chart_lists R n m k A0 A0
  S U tube Xi D curved V P W A K phi psi M0 C0 geo chart ck ka cm dc dm
  L t1 l ow rl bounds patch ap d0 q qp C1 delta tc (2*k) h0 100 32 Cp Cb W Z1 DZ
  cfg ln (ler0n R 32) depth0 y Z rho (push rho) lp inside var transfer
  D1 N0 J1 b t beta ms dn (ltW c1) bp bh bm nn jn t1' size poly bt
  (fine0 t late) base restrict a Cmaj dp overlap price x4 xt step gain nb b2
  cb0 ct ratio majority.
pose w := exp0 (b+RealExponential.logarithm l)*Num.sqrt d.
have wn : 0 <= w := mulr_ge0 (ltW (real_exponential_positive laws _)) (sqrtr_ge0 _).
have root : 0 < Num.sqrt d by rewrite sqrtr_gt0; exact (real_exponential_positive laws (-t)).
have rp : 0 < r := mulr_gt0 lp (mulr_gt0 (real_exponential_positive laws (6*b)) root).
pose g := aer_height_coordinates S Z1.
pose good := fun (x : Y) (u : R) (v : 'I_q -> Z0) =>
  aer_majority_configuration V (point S) P g Ha
    ((fun z => psi (map0 z)) @` ob x (1/16*u)) v (tol l t) delta.
have size0 : 16+J1*(20*N0+7) <= RealExponential.logarithm t.
  apply: le_trans _ size; by rewrite lerDl mulr_ge0 ?ler0n.
have cheap := @aer_separation_bottom_rule R n m k S U tube Xi D curved V P
  W A K phi psi geo chart ck ka y l Z lp inside d0 W S Z1 DZ (2*k) frame
  q qp a r label r delta rp split0 M0 C0 cm dc dm A0 A0 L t1 rl bounds
  patch ap ln j k kappa C t2 h p0 surface reg parent cells outer short
  (fun z hz => height z hz.1 hz.2)
  rho (push rho) D1 t transfer var scales (lexx r) (ltW kp) small0
  N0 J1 w good dn nn jn t1' size0 poly bt provide.
have scalar := @aer_separation_scalar_supply R n m k A0 A0 S U tube Xi D curved V P
  W A K phi psi M0 C0 geo chart ck ka cm dc dm L t1 l ow rl bounds patch ap
  y Z q rho (push rho) lp inside var transfer ln D1 N0 J1 b t (coarse t late).
have [I [unit0 norm close slope]] := @aer_separation_horizontal_bounds R n m
  A K psi M0 j k p0 dm jp kn convex reg high reference narrow ka outer.
have norm0 z (hz : (map0 @` Z) z) := norm z (inside _ hz).
have near z (hz : (map0 @` Z) z) := close z (inside _ hz).
have [E0 sys] := horizontal S W A phi psi C0 M0 y l k p0 I Z chart
  (aer_tube_manifold tube) ow cm dc dm lp parent kn cz sub unit0 norm0 near slope.
have bn := mulr_ge0 cn (mulr_ge0 kn (ler0n R 4)).
have variation := @aer_separation_transport_rule R m n S W A K Z phi psi
  C0 M0 E0 (fun z => gs (E0 z)) l (C2*(k*(4* p0))) y sys
  k U tube Xi D curved V P geo q rho mn h hn height p0 B0 gamma t
  maps t1' parent bn db scale.
exact (@aer_separation_plan_application R m y l lp d0 q D1 N0 J1 C A1 As
  Cg kappa J0 P0 H0 rho (coord nu) (coord Ha) tilt cost far mm rm mh rh
  mt rt mc rc mf rf tv order t b gamma Z w good a descend big poly bt bound
  gn gp wn unit mass initial carry cheap scalar variation).
Qed.
End SeparationAtChart.
