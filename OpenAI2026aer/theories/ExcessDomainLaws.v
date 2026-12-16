(** OpenAI (2026), Section 5. The unit measures and the mass bound. *)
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
  GaussianCutoff ExcessWitness ExcessRun ExcessPath
  ExcessOutput FluxPlacement ContactCell ContactMeasure LocalisationBackground
  ExcessLocal ExcessParameters SignedExcessRates BandChoice TotalVariation.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  RadonMeasureUP DaniellIntegralUP CompactSupportFunctionUP.
From Federer Require Import RealExponentialLaws.
From OpenAI2026aer Require Import SeparationGeometry ChartCoordinates SelectionLaws.
From Federer Require Import EuclideanLebesgueDimensions EuclideanLebesgueHaar
  BorelFamilyBasic.
From OpenAI2026aer Require Import ExcessDomain SeparationCoordinateTransport
  ContactMassOrder MassVariation FluxArea ContactMetric ContactBad ContactFarChart.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessDomainLaws.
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

Local Notation period := (16*1:R).
Local Notation cell := (@aer_contact_cube R m period).
Local Notation YY := [the metricType R of Y].
Local Notation ZZ := [the metricType R of (@metric_subset R YY cell)].
Local Notation inc := (fun z : ZZ => (val z : Y)).
Local Notation G := (@aer_contact_gaussian R m period).

Variables (curved : bool) (j q : nat) (k kappa : R)
  (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
  (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H)
  (rho : set Y -> \bar R) (p0 h : R) (y : Y) (l T0 : R)
  (Z : T -> ZV) (DZ : T -> Hom T ZV).
Local Notation Z1 := (fun x => adj (Z (phi x))).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation supp := (U `&` measure_support weight).
Local Notation laws := (@RealExponential.laws R).

Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation nu := (measure_pushforward p weight).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` K))).
Local Notation tilt := (coord (proj (aer_tube_tilt tube))).
Local Notation ref := (coord (proj (@aer_tube_weight R n m S U Xi D curved))).
Local Notation tot := (@aer_contact_total R Y rho tilt ref).
Local Notation unit := (@aer_base_inverse R T y l).
Local Notation dil := (@aer_base_dilation R T y l).
Local Notation push u := (measure_pushforward (unit : Y -> Y) u).
Local Notation price := ((l^+m)^-1).
Local Notation place u := (@aer_contact_placed_measure R m 0 1 price (push u)).
Local Notation tau := (place tot).
Local Notation mu := (@aer_flux_placed R m y l tot).
Local Notation back := (@aer_flux_return R m y l).
Local Notation g := (aer_height_coordinates S Z1).
Local Notation support := (psi @` K).
Local Notation patch := (cb 0 (4*1)%R).
Local Notation domain := (@aer_excess_domain R n m curved j q k kappa S U W A K
  phi psi Xi D V P rho p0 h y l T0 Z DZ).

Local Notation K1 := ((unit : Y -> Y) @` K).
Local Notation N0 := (push (coord nu)).
Local Notation H0 := (push (coord Ha)).
Local Notation P0 := (push tilt).
Local Notation Q0 := (push ref).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation image := (@aer_flux_placed R m y l).
Hypothesis geom : domain.

(** Source for [aer_excess_domain_energy]: blueprint eq:ex:bank.
    Projection is over the compact chart, so both measures
    have finite mass. *)
Lemma aer_excess_domain_energy :
    (is_measure tilt /\ is_radon_measure tilt /\ (tilt setT < +oo)%E) /\
    (is_measure ref /\ is_radon_measure ref /\ (ref setT < +oo)%E).
Proof.
have [first [second _]] :=
  @aer_contact_chart_energy_laws R n m k S U tube Xi D curved V P
    W A K phi psi (aer_excess_domain_tube geom) (aer_excess_domain_chart geom)
    (aer_excess_domain_compact geom) (aer_excess_domain_inside geom)
    setT (open_borel_set openT).
by split.
Qed.

(** Source for [aer_excess_domain_measures]: blueprint eq:ex:bank
    and eq:st:scaling. The unnormalised pushforward of
    the variation is the variation of the two pushed
    mass measures. The common volume factor is applied
    to the test values separately. *)
Theorem aer_excess_domain_measures :
    exists (m1 : is_measure N0) (r1 : is_radon_measure N0)
      (m2 : is_measure H0) (r2 : is_radon_measure H0),
      [ /\ aer_total_variation (aer_mass_action m1 r1 m2 r2 q%:R) (push rho),
        is_measure P0, is_radon_measure P0, is_measure Q0 & is_radon_measure Q0 ].
Proof.
have lp := aer_excess_domain_radius geom.
have [mn [rn [mh [rh tv]]]] := aer_excess_domain_variation geom.
have [[mp [pr _]] [mq [rq _]]] := aer_excess_domain_energy.
destruct (@aer_separation_transport_variation R m y l lp (coord nu) (coord Ha)
  rho q%:R mn rn mh rh tv (ler0n R q)) as [m1 [r1 [m2 [r2 tv0]]]].
have [mp0 pr0] := @aer_separation_transport_radon R m y l lp tilt mp pr.
have [mq0 rq0] := @aer_separation_transport_radon R m y l lp ref mq rq.
by exists m1,r1,m2,r2.
Qed.

(** Source for [aer_excess_domain_area]: blueprint
    eq:ex:moment-derivative and eq:pk:bad-mass.
    The area estimate uses only the coordinate
    distortion and the mass variation. *)
Theorem aer_excess_domain_area (L : R) :
    (2 <= j)%N -> q%:R*2^+m <= L ->
    forall H0, H0 `<=` cb mid (4*1)%R ->
      (image (coord nu) H0 <= L%:E * vol H0 + mu H0)%E.
Proof.
move=> jp size.
have lp := aer_excess_domain_radius geom.
have chart := aer_excess_domain_chart geom.
have [C0 [M0 [_ cm dc dm]]] := aer_chart_derivatives chart.
have bound := aer_contact_interior_reference_metric (aer_excess_domain_reference geom).
have [mn [rn [mh [rh tv]]]] := aer_excess_domain_variation geom.
have [[mp _] [mq _]] := aer_excess_domain_energy.
have mr := aer_total_measure tv.
have mass := @aer_contact_mass_variation_order R Y (coord nu) (coord Ha) rho
  q%:R mn rn mh rh (ler0n R q) tv.
exact (@aer_flux_area_order R m n S U W A phi psi k tube M0 j chart dm jp
  (aer_excess_domain_convex geom) (aer_excess_domain_regular geom)
  (aer_excess_domain_high geom) bound (aer_excess_domain_width geom) K
  (aer_excess_domain_inside geom) (coord nu) rho tilt ref q%:R y l L lp
  (aer_excess_domain_room geom) (ler0n R q) size mr mp mq mass).
Qed.
End ExcessDomainLaws.
