(** OpenAI (2026), Section 5. The frame for the configuration lists. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward MeasureRestriction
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

From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import RealMetricBackground StieltjesDistributionFunction.
From OpenAI2026aer Require Import BaseDilation ContactPlacement ContactWeight
  ContactGaussian ContactHeatKernel ContactBorelSource ContactTransfer
  GaussianCutoff ExcessWitness ExcessRun FluxWindow FluxPlacement GridReverse FluxRun FluxBandPrices FluxPhysical FluxBandControl FluxArea FluxPatchRoom
  FluxRadius ExcessProjection ContactMassOrder ChartCoordinates SelectionLaws
  FixedChartConfiguration DilationRoom DilationMetric ContactBad ContactMetric
  TotalVariation MassVariation InwardSelection SeparationGeometry SeparationRooms
  SeparationCoordinateTransport SeparationIsomorphism SeparationDilation.
From Federer Require Import EuclideanBallVolume RealExponentialLaws
  NormOperatorNormUP ContinuousOperatorUP InnerNormInequalities MeasureRestriction
  EuclideanRectangularAdjoint NormDifferentialLocal.
From OpenAI2026aer Require Import ContactCellLaw ContactCellInterior ContactSmallTest
  ContactSmallThreshold ContactSmallScaled ContactInteriorUniform SeparationTransportRule.
From OpenAI2026aer Require Import ContactBaseRoom SelectionBounds
  ExcessConfigurationLaw NormalChartFields.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessConfigurationFrame.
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
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation mid := (@aer_contact_midpoint R m (16*1)).
Local Notation shift := (@aer_contact_displacement R m 0 1).
Local Notation avg := (@aer_contact_average R m (@aer_contact_gaussian R m (16*1))).
Local Notation val0 := (@radon_value R Y).
Local Notation d0 := (n-m)%N.

Local Notation h0 := ((1:R)/128).
Local Notation vol := (@euclidean_unit_ball_volume R m).
Local Notation laws := (@RealExponential.laws R).
Local Notation height := (m%:R*40:R).
Local Notation A1 := (80*(height+1)).
Variables (curved : bool) (j q : nat) (qp : (0 < q)%N)
  (k A0 B0 t0 C1 tc delta d1 : R) (Cp Cb : R -> R).
Local Notation low := (A0^-1* vol).
Local Notation top := (A0* vol).
Local Notation loss := (2^+m*(1+2^+m* k^+2)+A0*(8* B0)).

(** Source for [aer_excess_configuration_rules]: blueprint
    ex:initialization and eq:ex:rough-height. The upper
    bound on the normalised mass is fixed for all charts. *)
Record aer_excess_configuration_rules : Prop := {
  aer_excess_rules_lower : 2 <= A0;
  aer_excess_rules_loss : 0 <= B0;
  aer_excess_rules_count : aer_patch_count_law n m k A0 A0 B0 t0;
  aer_excess_rules_patch :
    aer_fixed_chart_law n m k A0 A0 d0 (2* k) h0 100 qp Cp Cb delta C1 tc;
  aer_excess_rules_threshold : forall e, 0 <= e <= d1 ->
    [ /\ 0 <= e <= t0, e/low <= 1/4, loss*e/low*(1+q%:R) <= 1/4 & 2^+m*e <= tc ];
  aer_excess_rules_metric :
    forall (A Q : set Y) (psi : T -> E) (M : T -> Hom T E) (j : nat) (k r : R),
    (2 <= j)%N -> 0 <= k -> 0 <= r -> k* r <= 1 ->
    is_inner_convex A -> Q `<=` A -> (forall z, Q z -> k* NT z <= 1/6) ->
    norm_class GT GN A psi j -> cls A psi j k ->
    aer_contact_interior_metric A psi k ->
    norm_class GT GO A M 1%N ->
    (forall z, A z -> has_norm_differential NT N A psi z (M z)) ->
    aer_base_metric_bounds A M Q r A0 A0
}.

Variables (S U W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H)
  (rho : set Y -> \bar R) (l : R) (Z : T -> ZV) (DZ : T -> Hom T ZV).
Local Notation Z1 := (fun x => adj (Z (phi x))).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation supp := (U `&` measure_support weight).
Local Notation p := (point S).
Local Notation law := (@aer_excess_configuration_law R n m k A0 S U tube Xi D curved V P
  Q phi psi l d0 q qp C1 delta Cp Cb Z1 rho d1).

Local Lemma excess_frame_radii (v : R) :
    0 < v -> [ /\ 0 < 2*v, 4*(2*v) <= 32*v, 8*(2*v) <= 32*v & 8*v <= 32*v ].
Proof. by move=> vp; split; lra. Qed.

(** Source for [aer_excess_configuration_frame]: blueprint
    ex:initialization and eq:ex:rough-height. Restrict
    the inherited frame to the eightfold enlargement.
    The room estimate for twice the original radius
    requires agreement on the sixteenfold enlargement. *)
Theorem aer_excess_configuration_frame :
  (2 <= j)%N -> 0 <= k -> (curved = false -> k = 0) ->
  aer_excess_configuration_rules ->
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  open W -> is_inner_convex A -> psi @` A = S -> compact Q -> Q `<=` A ->
  (forall z, A z -> k*NT z <= 1/6) ->
  norm_class GT GN A psi j -> cls A psi j k ->
  aer_contact_interior_reference A psi k ->
  is_norm_class_one_field NT oz A Z DZ ->
  (forall x, A x -> range (Z x) = inner_normal_cone N B S (psi x)) ->
  (forall x, A x -> forall v w, B (Z x v) (Z x w) = BZ v w) ->
  (forall x, A x -> forall u v, N (DZ x u v) <= k*NT u*NZ v) ->
  aer_chart_variation S V Q phi psi q rho ->
  (forall x, supp x -> k*N (x-p x) <= 1/16) ->
  0 < l -> l <= 1 -> k* l <= 1 -> law.
Proof.
move=> jp kn flat [a2 bn patch cfg scales metric]
  geo chart ow convex image cq qa narrow reg high ref0 dg normal iso der
  var thin lp l1 kl.
have ap := lt_le_trans (ltr0n R 2) a2.
have bound0 := aer_contact_interior_reference_metric ref0.
have [C0 [M0 [_ cm dc dm]]] := aer_chart_derivatives chart.
have bounds := metric A Q psi M0 j k l jp kn (ltW lp) kl convex qa
  (fun z hz => narrow z (qa _ hz)) reg high bound0 cm dm.
have [D1 frame] := @aer_separation_normal_bounds R n m S W A phi psi C0 M0
  k chart dc dm kn ref0 narrow Z DZ curved flat image dg normal iso der.
have rl := le_trans l1 (le_trans (ler1n R 2) a2).
have small : 4*32*h0 <= 1 by lra.
have inside a v (fit : cb a (32*v) `<=` Q) r (vr : r <= 32*v) :
    ob a r `<=` A.
  by move=> z hz; apply: qa; apply: fit; exact (le_trans (ltW hz) vr).
apply: (@aer_excess_configuration_supply R n m k A0 A0 S U tube Xi D curved V P
  W A Q phi psi M0 C0 geo chart cq qa cm dc dm ow ap B0 t0 l rl bounds patch
  d0 q qp C1 delta tc (2*k) h0 100 32 Cp Cb W Z1 D1 cfg bn (ler0n R 32)
  small rho d1 var).
- move=> d /andP[dn dd].
  have two : (1:R) <= 2^+m := exprn_ege1 m (ler1n R 2).
  have tp := lt_le_trans ltr01 two.
  have en := divr_ge0 dn (ltW tp).
  have ed : d/2^+m <= d by
    apply: (ler_piMr dn); rewrite invf_le1.
  have [small0 gap paid ok] := scales _ (introT andP (conj en (le_trans ed dd))).
  by rewrite mulrCA mulfV ?gt_eqF // mulr1 in ok; split.
- move=> a v vp short fit.
  have [little big ok _] := excess_frame_radii vp.
  apply: (@aer_contact_base_room R m n S U W A phi psi V d0 Z1 k tube M0 C0 j
    chart dc dm jp image convex reg high bound0 narrow Z DZ dg iso der
    a (2*v) h0 little small (inside _ _ fit _ big)).
  + exact (fun z hz _ => thin z hz).
  move=> y hy.
  have ay := inside _ _ fit _ ok y hy.
  by rewrite (norm_coordinate_cancel chart ay).
move=> a v vp short fit.
apply: (aer_selection_frame_subset _ frame).
rewrite -image; move=> _ [z hz <-]; exists z=> //.
have [_ _ _ ok] := excess_frame_radii vp.
exact (inside _ _ fit _ ok z hz).
Qed.
End ExcessConfigurationFrame.
