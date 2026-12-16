(** OpenAI (2026), Section 5. The scalar estimate on the unit patch. *)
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
From Federer Require Import EuclideanBallVolume.
From OpenAI2026aer Require Import SeparationPhysical
  ExcessAdjusted ExcessConfigurationLaw ExcessConfigurationFrame
  ExcessFixed ExcessDomain ExcessSignedTransfer SignedGaussian.
From OpenAI2026aer Require Import ContactBad MassVariation SeparationIsomorphism
  SeparationCoordinateTransport HorizontalScaling ExcessDomainLaws
  ExcessUnitScalar ExcessScalarSupply ExcessUniformCells.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessDomainScalar.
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


(** Source for [aer_excess_cell_price]: blueprint eq:ex:maximiser-bounds.
    The local scalar estimate precedes the choice of
    the price of the reference measure. *)
Definition aer_excess_cell_price (q : nat) (k A0 B0 : R) :=
  2^+m*(1+2^+m* k^+2)+A0*((8+4*q%:R)*B0)+1.

(** Source for [aer_excess_scalar_price]: blueprint eq:ex:derivatives.
    Include the overlap of the enlarged cells. *)
Definition aer_excess_scalar_price (q : nat) (k A0 B0 : R) :=
  aer_excess_cell_price q k A0 B0*exp0 1*((4*(20+1))^+m*exp0 1).

(** Source for [aer_excess_scalar_positive]: blueprint eq:ex:derivatives. *)
Lemma aer_excess_scalar_positive (q : nat) (k A0 B0 : R) :
    0 <= A0 -> 0 <= B0 ->
    1 <= aer_excess_cell_price q k A0 B0 /\ 1 <= aer_excess_scalar_price q k A0 B0.
Proof.
move=> an bn.
have one : 1 <= aer_excess_cell_price q k A0 B0.
  rewrite /aer_excess_cell_price lerDr.
  have tn := exprn_ge0 m (ler0n R 2).
  exact (addr_ge0 (mulr_ge0 tn (addr_ge0 ler01 (mulr_ge0 tn (sqr_ge0 k))))
    (mulr_ge0 an (mulr_ge0 (addr_ge0 (ler0n R 8) (mulr_ge0 (ler0n R 4) (ler0n R q))) bn))).
have ep : 1 <= exp0 1 by rewrite -[leLHS](real_exponential_zero (@RealExponential.laws R))
  real_exponential_order ler01.
have le : (1:R) <= 4*(20+1) by lra.
have mult (x y : R) (xp : 1 <= x) (yp : 1 <= y) : 1 <= x*y :=
  le_trans xp (ler_peMr (le_trans ler01 xp) yp).
split=> //; exact (mult _ _ (mult _ _ one ep) (mult _ _ (exprn_ege1 m le) ep)).
Qed.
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

Variables (qp : (0 < q)%N) (A0 B0 t0 C1 tc delta d1 : R)
  (Cp Cb : R -> R) (C ts : R).
Local Notation fixed := (@aer_excess_fixed R n m curved j q qp k kappa A0 B0 t0
  C1 tc delta d1 Cp Cb C ts).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation top := (A0*euclidean_unit_ball_volume R m).
Local Notation cfg := (@aer_excess_configuration R n m A0 S U V P psi d0 q qp
  C1 delta Cp Cb Z1).
Local Notation listQ := ('I_q -> Z0)%type.
Local Notation Zs := (inner_metric_space hZ).
Local Notation scale := (fun u : listQ => (fun i => (l^-1 *: u i : Zs))).
Local Notation law := (@aer_excess_configuration_law R n m k A0 S U tube Xi D curved V P
  K phi psi l d0 q qp C1 delta Cp Cb Z1 rho d1).

Hypotheses (jp : (2 <= j)%N) (kn : 0 <= k)
  (geom : domain) (constants : fixed) (wide : 16*k <= kappa*T0).

(** Source for [aer_excess_domain_lists]: blueprint
    ex:initialization and eq:ex:rough-height. *)
Theorem aer_excess_domain_lists : (curved = false -> k = 0) -> law.
Proof.
move=> flat.
have [kl thin] := aer_excess_domain_thin geom kn wide.
have der := aer_excess_domain_connection geom.
exact (@aer_excess_configuration_frame R n m curved j q qp k A0 B0 t0 C1 tc
  delta d1 Cp Cb S U W A K phi psi tube Xi D V P rho l Z DZ jp kn flat
  (aer_excess_fixed_rules constants) (aer_excess_domain_tube geom)
  (aer_excess_domain_chart geom) (aer_excess_domain_ambient geom)
  (aer_excess_domain_convex geom) (aer_excess_domain_image geom)
  (aer_excess_domain_compact geom) (aer_excess_domain_inside geom)
  (aer_excess_domain_width geom) (aer_excess_domain_regular geom)
  (aer_excess_domain_high geom) (aer_excess_domain_reference geom)
  (aer_excess_domain_derivative geom) (aer_excess_domain_normal geom)
  (aer_excess_domain_isometry geom) (fun z hz u v => (der z hz u v).1)
  (aer_excess_domain_variation geom) thin (aer_excess_domain_radius geom)
  (aer_excess_domain_unit geom) kl).
Qed.

Variables (x : Y) (F0 s c : R) (f : Y -> line).
Local Notation top0 := (@aer_excess_roof R T0 F0).
Local Notation b0 := (@aer_contact_ball_constant R m).
Local Notation C0 := (aer_excess_scalar_price q k A0 B0).
Local Notation J0 := (aer_excess_cell_price q k A0 B0).
Local Notation test := (fun z => aer_local_gaussian (x-shift) z f).
Local Notation D0 := (fun z => price*val0 (push tilt) (test z)).
Local Notation Y0 := (fun z => price*val0 (push ref) (test z)).
Local Notation G0 := (fun z => avg mu (x,z)).
Local Notation err := (exp0 (-(F0^+2/2))).

(** Source for [aer_excess_domain_scalar]: blueprint
    eq:ex:maximiser-bounds and eq:ex:threshold-cells.
    The estimate starts at the lower contact radius.
    This includes the short interval used to start
    the one-well comparison. *)
Theorem aer_excess_domain_scalar :
    1 < T0 -> 8 <= F0 -> log0 T0 <= F0/2 -> F0^+4 <= T0 -> 0 < s ->
    0 < c -> @aer_excess_periodic_bound R m c ->
    c^-1 <= F0 -> log0 (b0^-1) <= F0 -> log0 80 <= F0 ->
    8*(m%:R+1) <= F0 -> 4*1*(5*2^+m) <= F0 -> err <= d1 ->
    is_measure tau -> is_radon_measure tau -> (tau setT <= (exp0 (-T0))%:E)%E ->
    mdist mid x <= 1 ->
    continuous f -> (forall z, 0 <= f z <= 1) ->
    (forall z, mdist (x-shift) z <= 1 -> f z = 1) ->
    (forall z, ~ patch z -> f z = 0) ->
    (forall z, s <= z <= 2*top0 -> G0 z <= exp0 (-(F0^+2))) ->
    forall z, s <= z -> 2*T0*z <= top0 ->
      G0 z <= C0*(D0 z+Y0 z)+exp0 (-T0)/2.
Proof.
move=> t1 fp lt size sp cp period0 cc base eighty dim big small mt rt budget near
  cf values on off hit.
have [a2 bn count cfg0 scales metric] := aer_excess_fixed_rules constants.
have [kl _] := aer_excess_domain_thin geom kn wide.
have ap := lt_le_trans (ltr0n R 2) a2.
have cn := le_trans ler01 (@aer_excess_scalar_positive q k A0 B0 (ltW ap) bn).1.
have chart := aer_excess_domain_chart geom.
have ck := aer_excess_domain_compact geom.
have ka := aer_excess_domain_inside geom.
have lp := aer_excess_domain_radius geom.
have [C' [M' [_ cm dc dm]]] := aer_chart_derivatives chart.
have bound := aer_contact_interior_reference_metric (aer_excess_domain_reference geom).
have estimates := metric A K psi M' j k l jp kn (ltW lp) kl
  (aer_excess_domain_convex geom) ka (fun z hz => aer_excess_domain_width geom (ka _ hz))
  (aer_excess_domain_regular geom) (aer_excess_domain_high geom) bound cm dm.
have inside : dil @` patch `<=` K.
  rewrite mulr1 (@aer_horizontal_outer R m y l lp).
  exact (aer_excess_domain_room geom).
have transfer H0 : push rho H0 = rho (dil @` H0).
  by rewrite /measure_pushforward
    (@aer_separation_inverse_image R Y dil unit
      (@aer_base_dilationK R T y l lp) (@aer_base_inverseK R T y l lp)).
have rl := le_trans (aer_excess_domain_unit geom) (le_trans (ler1n R 2) a2).
have pos := ltW (real_exponential_positive laws (-(F0^+2/2))).
have [tiny gap paid _] := scales _ (introT andP (conj pos small)).
have cells := @aer_excess_scalar_supply R n m k A0 A0 S U tube Xi D curved V P
  W A K phi psi M' C' (aer_excess_domain_tube geom) chart ck ka cm dc dm B0 t0 l
  (aer_excess_domain_ambient geom) rl estimates count ap y q rho (push rho) lp inside
  (aer_excess_domain_variation geom) transfer bn.
destruct (@aer_excess_domain_measures R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ geom) as [mn [rn [mh [rh [tv mp pr mq rq]]]]].
have pp : 0 < price by rewrite invr_gt0 exprn_gt0.
exact (@aer_excess_uniform_cells R m price (push rho) (push tilt) (push ref)
  pp (aer_total_measure tv) (aer_total_radon tv) mp pr mq rq x mt rt T0 F0 s J0 c f
  t1 fp lt size sp cn cp period0 cc base eighty dim big budget near cf values on off hit
  (fun z => cells F0 z T0 tiny gap paid)).
Qed.
End ExcessDomainScalar.
