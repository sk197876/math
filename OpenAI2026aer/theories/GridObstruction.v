(** OpenAI (2026), Section 6. A contact at which no band admits a traversal. *)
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
  GaussianCutoff ExcessWitness ExcessRun FluxWindow FluxPlacement GridReverse.
From Federer Require Import EuclideanLebesgueDimensions RealExponentialLaws.
From OpenAI2026aer Require Import GridScale GridForest GridShifts GridBorel
  GridVolume GridDensity GridPacked ChargeRadius FluxPhysical ExcessOutput
  GridStrongRoute ExcessPath GridFromPath GridThreshold GridArrival GridSpacing GridPayment
  ExcessLocal ExcessParameters SignedExcessRates BandChoice ContactCell.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridObstruction.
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

Local Notation laws := (@RealExponential.laws R).
Local Notation label := ({ffun 'I_m -> int}).
Local Notation id0 := [the countType of (nat * label)%type].
Local Notation grids := [the finType of {ffun 'I_m -> 'I_3}].
Local Notation shifts := (@aer_grid_shift m).
Local Notation cubes := (fun t => @aer_grid_cube R m (shifts t)).
Local Notation dn mu := (fun t => @aer_grid_density R m mu (shifts t)).
Local Notation spread mu := (@aer_grid_spread R Y id0 grids cubes (dn mu) mu).
Local Notation factor := (@aer_charge_radius R m 2 1).

Variables (curved : bool) (j q : nat) (k L2 C C0 c0 Q0 : R).

Variables (eps b0 : R) (k0 : nat).
Local Notation cell := (@aer_contact_cube R m (16*1)).
Local Notation finite := (@aer_contact_finite_measure R Y).
Local Notation price := (@aer_grid_charge R m).
Local Notation level T0 := (@aer_signed_rate R q.+1 T0).
Local Notation roof T0 := (@aer_excess_roof R T0 (level T0)).
Local Notation delta T0 := (exp0 (-((level T0)^+2))).
Local Notation eta T0 := (exp0 (-(2*(level T0)))).
Local Notation d T0 := (exp0 (-T0)).
Local Notation w T0 := (2*(level T0)^+3).
Local Notation contact T0 mu := (@aer_excess_contact R m (16*1) mu
  (delta T0) (roof T0)).
Local Notation bound := (@aer_grid_from_path R n m curved j q.+1 k
  L2 C C0 c0 Q0 k0 eps b0).

(** Source for [aer_grid_obstruction]: blueprint pk:completion and
    eq:pk:all-contact-bound. Choose the point for the
    argument of Section 5. A traversal at this point
    would place its threshold ball in the terminal set. *)
Theorem aer_grid_obstruction :
  (0 < m)%N -> 0 < eps <= 1/80 -> 1 <= Q0 -> bound ->
  exists T1, 1 < T1 /\ forall T0, T1 <= T0 ->
  forall (bands : nat -> R) (c h1 : R),
  aer_band_spacing q T0 c h1 bands ->
  0 < roof T0 <= 1 ->
  forall (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
    (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (rho : set Y -> \bar R) (y : Y) (l : R)
    (Z : T -> ZV) (DZ : T -> Hom T ZV)
    (h : set Y -> \bar R) (E0 : set Y) (f : Y -> line) (U0 : Y -> R -> R)
    (nu : set Y -> \bar R),
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  open W -> open A -> is_inner_convex A -> psi @` A = S ->
  compact K -> K `<=` A ->
  (forall z, A z -> k* NT z <= 1/6) ->
  norm_class GT GN A psi j -> cls A psi j k ->
  aer_contact_interior_reference A psi k ->
  is_norm_class_one_field NT oz A Z DZ ->
  (forall x, A x -> range (Z x) = inner_normal_cone N B S (psi x)) ->
  (forall x, A x -> forall v w, B (Z x v) (Z x w) = BZ v w) ->
  (forall x, A x -> forall u v,
    N (DZ x u v) <= k* NT u* NZ v) ->
  aer_chart_variation S V K phi psi q.+1 rho ->
  (forall z, (U `&` measure_support (@local_varifold_weight R n m U V)) z ->
    k* N (z-point S z) <= 1/16) ->
  0 < l -> l <= 1 -> k* l <= 1 -> cb y (4* l) `<=` K ->
  let Z1 := fun x => adj (Z (phi x)) in
  let F := fun v : bundle U => point S (pt (set_val v)) in
  let proj := fun w : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand w)) in
  let coord := fun mu => measure_pushforward (phi : X -> Y)
    (measure_restrict mu (psi @` K)) in
  let tilt := coord (proj (aer_tube_tilt tube)) in
  let cost := coord (proj (@aer_tube_weight R n m S U Xi D curved)) in
  let total := @aer_contact_total R Y rho tilt cost in
  let mu := @aer_flux_placed R m y l total in
  is_measure tilt -> is_measure cost -> @aer_contact_finite_measure R Y mu ->
  finite h -> mu (~` cell) = 0%E -> (mu setT <= (d T0)%:E)%E ->
  ((eta T0* d T0)%:E <= h E0)%E ->
  (forall x, E0 x -> exists s v,
    [ /\ contact T0 mu f U0 (eta T0) nu x s v, mdist mid x <= 1,
      avg h (x,s) <= (Q0+3)* delta T0 &
      forall t, s <= t <= 2* roof T0 -> avg mu (x,t) <= delta T0 ]) ->
  exists x s v,
    [ /\ contact T0 mu f U0 (eta T0) nu x s v, mdist mid x <= 1,
      forall t, s <= t <= 2* roof T0 -> avg mu (x,t) <= delta T0 &
      forall i, (i <= q)%N ->
        ~ @aer_excess_output R n m S U K phi psi k tube V (aer_height_coordinates S Z1)
          y l tilt mu x v (log0 (roof T0)) T0 (level T0) (bands i) eps C C0 c0 Q0 L2 ].
Proof.
move=> mp ep q1 route.
have cp : 0 < Q0+3 by lra.
have [T1 [one ready]] := @aer_grid_threshold R m q.+1 k0 factor #|grids|%:R
  (price (Q0+3)) b0 L2 (ltn0Sn _).
exists T1; split=> // T0 late bands c h1 levels roof0
  S U W A K phi psi tube Xi D V P rho y l Z DZ h E0 f U0 nu
  geo chart ow oa convex image ck ka narrow reg high ref0 dg normal iso der
  var thin lp l1 kl room Z1 F proj coord tilt cost total mu mt mc fm
  fh null small paid source.
have [[big logT f4 f2 low] [[short fee size grid jump] [budget _]]] := ready T0 late.
have fhigh := le_trans (ltac:(by rewrite ler_nat) : (2:R) <= 4) f4.
have [x [s [v [region [hit near cap all out]]]]] :=
  @aer_grid_arrival R m mu q k0 bands eps T0 c h1 h E0 (Q0+3)
    (roof T0) (d T0) f U0 nu mp fh fm null cp (real_exponential_positive laws _)
    short small paid ep fhigh fee size grid jump levels source.
exists x,s,v; split=> // i iq output.
have [_ [sp [/andP[sv _] _]]] := hit.
have [_ _ _ bb bt] := @aer_grid_spacing R q T0 c h1 b0 L2 bands
  fhigh low budget levels i iq.
have vp := lt_le_trans sp sv.
have small0 : exp0 (log0 (roof T0)) <= 1
  by rewrite (real_exponential_logarithm laws (andP roof0).1); exact (andP roof0).2.
apply: out.
exact (route S U W A K phi psi tube Xi D V P rho y l Z DZ x v
  (log0 (roof T0)) T0 (level T0) (bands i) geo chart ow oa convex image ck ka
  narrow reg high ref0 dg normal iso der var thin lp l1 kl room near
  (lt_trans ltr01 big) logT small0 vp f2 bb bt mt mc fm output region (all _ iq)).
Qed.
End GridObstruction.
