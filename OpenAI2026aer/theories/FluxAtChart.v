(** OpenAI (2026), Lemma 6.2. Dilation and the physical frame. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxAtChart.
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
  (k K1 L2 A0 B0 t0 C1 tc : R) (Cp Cb : R -> R)
  (i i1 i2 : nat) (p0 eps b0 : R).
Local Notation k0 := ((i1+i1+10+4+2)%N).
Local Notation low := (A0^-1* vol).
Local Notation top := (A0* vol).
Local Notation loss := (2^+m*(1+2^+m* k^+2)+A0*(8* B0)).
Local Notation count := (((i.+1+5)*7)%N).
Local Notation prices B1 := (@aer_flux_band_prices R m q low top loss C1
  (Cp p0) t0 tc K1 L2 i2 i1 B1 (pow B1 eps)).

(** Source for [flux_chart_depth]: blueprint eq:pk:moment-dilation. *)
Local Lemma flux_chart_depth : 4*32*h0 <= 1.
Proof. by lra. Qed.

(** Source for [aer_flux_at_chart]: blueprint pk:reverse and
    eq:pk:moment-dilation. The two dilations serve distinct
    purposes. The larger one pays for the list estimate,
    and the doubling pays for the tail of the tilt integral. *)
Theorem aer_flux_at_chart :
  (2 <= j)%N -> 0 <= k -> (curved = false -> k = 0) ->
  2 <= A0 -> 0 <= B0 -> 0 < L2 ->
  2 < p0 <= 3 -> m%:R*(1/2-1/p0) < 1 ->
  40* A1^+2 <= i%:R -> (count+10)%:R <= (p0-2)* i1%:R ->
  K1-2+m%:R <= i2%:R ->
  aer_patch_count_law n m k A0 A0 B0 t0 ->
  aer_fixed_chart_law n m k A0 A0 d0 (2* k) h0 100 qp Cp Cb (1/2) C1 tc ->
  (forall B1, b0 <= B1 -> prices B1) ->
  (forall (A Q : set Y) (psi : T -> E) (M : T -> Hom T E) (j : nat) (k r : R),
    (2 <= j)%N -> 0 <= k -> 0 <= r -> k* r <= 1 ->
    is_inner_convex A -> Q `<=` A -> (forall z, Q z -> k* NT z <= 1/6) ->
    norm_class GT GN A psi j -> cls A psi j k ->
    aer_contact_interior_metric A psi k ->
    norm_class GT GO A M 1%N ->
    (forall z, A z -> has_norm_differential NT N A psi z (M z)) ->
    aer_base_metric_bounds A M Q r A0 A0) ->
  @aer_flux_physical R n m curved j q k K1 L2 k0 eps b0.
Proof.
move=> jp kn flat a2 bn l2 range lim rate jump deg patch cfg plan metric.
move=> S U W A Q phi psi tube Xi D V P rho y l Z DZ x f a b T0 a0 F0 e t B1 A2 I
  geo chart ow oa convex image cq qa narrow reg high ref0 dg normal iso der
  var thin lp l1 kl room near tp logT roof it late bt order cont cf flat0
  Z1 F proj coord tilt cost total mu unit dil Q0 centre s level d L price G W0
  off mt mc fm run tilt2 hit.
have ap := lt_le_trans (ltr0n R 2) a2.
have bound0 := aer_contact_interior_reference_metric ref0.
have [C0 [M0 [_ cm dc dm]]] := aer_chart_derivatives chart.
have bounds := metric A Q psi M0 j k l jp kn (ltW lp) kl convex qa
  (fun z hz => narrow z (qa _ hz)) reg high bound0 cm dm.
have [D1 frame] := @aer_separation_normal_bounds R n m S W A phi psi C0 M0
  k chart dc dm kn ref0 narrow Z DZ curved flat image dg normal iso der.
have [cz maps unit0] := @aer_separation_transport_domain R m y l lp Q cq room.
have inside : dil @` Q0 `<=` Q by rewrite /dil /Q0 /unit maps.
have sub := subset_trans inside qa.
have depth0 := flux_chart_depth.
have base := @aer_separation_room R m n S U W A phi psi V d0 Z1 k tube
  M0 C0 j chart dc dm jp image convex reg high bound0 narrow Z DZ dg iso der
  y l h0 Q0 lp sub depth0 (fun _ => erefl) thin.
have restrict := @aer_separation_room_frame R m n S A psi d0 Z1 image
  y l Q0 lp sub curved W D1 (2* k) frame.
have lip := @aer_excess_projection R m n S U W A phi psi V k tube M0 C0 j
  chart dc dm jp convex reg high bound0 narrow Q qa thin.
have rl := le_trans l1 (le_trans (ler1n R 2) a2).
have prices0 := plan _ late.
have [size width [_ m1] bank _ _ [_ fee] _ _ _] := prices0.
pose M1 := @aer_flux_window R L.
pose J0 := A1* M1.
have sp := real_exponential_positive laws t.
have jt : 2 <= J0 <= T0.
  apply/andP; split; first exact (andP width).1.
  exact (le_trans (andP width).2 (le_trans (andP size).2 bt)).
have [short mass double] := @aer_flux_run_bounds R m mu x a b T0 a0 K1 F0 L2
  e A2 I run t J0 L _ i2 fm tp logT l2 roof it jt deg bank tilt2.
have hn := mulr_ge0 (ler0n R m) (ler0n R 40).
have [_ _ ok eqn _] := @aer_flux_radius_room R height M1 hn m1 l s lp sp short.
have enough := short.
rewrite -eqn in enough.
have right := @aer_flux_unit_room R m y l Q x lp room near _ enough.
have little := base centre _ (conj ok right).
have norm0 := restrict centre _ (conj ok right).
have [ew er] := @aer_flux_radius_equalities R height M1 l s.
rewrite ew in little.
rewrite er in norm0.
have [mn [rn [mh [rh tv]]]] := var.
have mr := aer_total_measure tv.
have mm := @aer_contact_total_measure R Y rho tilt cost mr mt mc.
pose nu := measure_pushforward (point S) (@local_varifold_weight R n m U V).
have mass0 := @aer_contact_mass_variation_order R Y (coord nu) (coord Ha) rho
  q%:R mn rn mh rh (ler0n R q) tv.
have area := @aer_flux_area_order R m n S U W A phi psi k tube M0 j
  chart dm jp convex reg high bound0 narrow Q qa
  (coord nu) rho tilt cost q%:R y l L lp room (ler0n R q) fee mr mt mc mass0.
exact (@aer_flux_band_control R n m k A0 A0 S U tube Xi D curved V P
  W A Q phi psi M0 C0 geo chart cq qa cm dc dm ow ap B0 t0 l rl bounds patch
  d0 q qp C1 (1/2) tc (2* k) h0 100 32 Cp Cb W Z1 D1 cfg bn (ler0n R 32) depth0
  rho y x s B1 eps level p0 i i1 f K1 L2 i2
  lp room near sp short order var mr mm fm mass area little norm0 lip.2 range lim
  (lexx _) cont cf flat0 off rate jump prices0 double hit).
Qed.
End FluxAtChart.
