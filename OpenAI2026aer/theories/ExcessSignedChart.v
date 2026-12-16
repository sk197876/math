(** OpenAI (2026), Section 5. The enlarged separated chart. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessSignedChart.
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

Variables (x : Y) (s a : R) (u : listQ).
Local Notation c := (@aer_far_coefficient R).
Local Notation deg := ((100* m.+1)%N%:R : R).
Local Notation b := (32*a*s).
Local Notation t := (@aer_excess_adjusted R a).
Local Notation d := (exp0 (-t)).
Local Notation r := (l*b).
Local Notation v := (l*(2*a*s)).
Local Notation threshold := (r*(exp0 (6*aer_separation_scale q.-1 t)*Num.sqrt d)).
Local Notation far := (@aer_contact_far_measure R n m k S U tube V K phi psi
  d0 Z1 q qp u threshold).
Local Notation split0 := (exists label, @aer_separated_groups R d0 q u label threshold).
Local Notation paid :=
  [ /\ 2*b <= 1, 0 < r <= l, cb (back x) (4*r) `<=` K &
    (tot (cb (back x) (4*r)) <= (d*r^+m)%:E)%E ].
Local Notation act := (@aer_contact_combination R Y (coord nu) (coord Ha) tilt ref far q%:R).
Hypotheses (kn : 0 <= k) (kp : 0 < kappa) (flat : curved = false -> k = 0)
  (geom : domain) (constants : fixed)
  (bounds : ts <= t <= T0) (large : paid)
  (list0 : cfg (back x) v d u) (split1 : split0).

Local Lemma excess_signed_radii : r/16 = v /\ C1/16*r = C1*v.
Proof.
by split; field; rewrite ?pnatr_eq0.
Qed.

(** Source for [aer_excess_signed_chart]: blueprint
    eq:ct:separated-estimate and eq:ex:threshold-cells.
    The separated chart has radius sixteen times that
    of the list. The height tolerance is physical. *)
Theorem aer_excess_signed_chart :
    forall f, @aer_inward_signed_weight R Y (back x) r f ->
      act C (c t) f <= pow t (-deg)*d*r^+m.
Proof.
have [label sep] := split1.
have [pos high0] := andP (aer_group_count_range sep false).
have many : (1 < q)%N := leq_ltn_trans pos high0.
have maj := aer_excess_configuration_majority list0.
have [sv cv] := excess_signed_radii.
have [_ /andP[rp rl] room mass] := large.
have [start last] := andP bounds.
have small : (curved = false /\ k=0) \/ p0+h <= exp0 (-(kappa*t)).
  case: (aer_excess_domain_small geom)=> [small|small]; first exact (or_introl small).
  right; apply: (le_trans small).
  by rewrite real_exponential_order lerN2; exact (ler_wpM2l (ltW kp) last).
destruct geom as [surface geo chart ow oa convex image ck ka outer narrow reg high
  ref0 gauge dg normal iso der var hn height lp l1 parent _ _].
have maj0 : aer_majority_configuration V p P g Ha (psi @` ob (back x) (r/16)) u
    (C1/16*r*Num.sqrt d) delta by rewrite sv cv.
exact (@aer_excess_fixed_separation R n m curved j q qp k kappa A0 B0 t0 C1 tc delta
  d1 Cp Cb C ts constants many S U W A K phi psi tube Xi D V P
  rho p0 h (back x) r t Z DZ u label surface geo chart ow oa convex image ck ka outer
  narrow reg high ref0 gauge dg normal iso der var hn height rp (le_trans rl l1)
  (le_trans rl parent) room start small mass maj0 sep).
Qed.

Variables (B1 tg Q0 z : R) (f : Y -> line).
Local Notation w := (aer_local_gaussian (x-shift) z f).
Local Notation value M := (price*val0 (push M) w).
Local Notation mass := (price*(val0 (push (coord nu)) w-q%:R*val0 (push (coord Ha)) w)).

(** Source for [aer_excess_signed_gaussian]: blueprint
    eq:ex:threshold-cells and eq:ex:transition. The same
    separated chart supplies all radii between the
    indicated fraction of s and s. *)
Theorem aer_excess_signed_gaussian :
    @aer_signed_gaussian R m B1 tg -> C <= Q0 -> tg <= a ->
    0 < a -> 0 < s -> s/a^+24 <= z <= s ->
    is_measure tau -> is_radon_measure tau ->
    continuous f -> (forall y, 0 <= f y <= 1) -> (forall y, ~ patch y -> f y = 0) ->
    (forall y, mdist (x-shift) y <= 1 -> f y = 1) ->
    avg mu (x,2*z) <= B1*exp0 (-a) ->
    2*mass-value tilt-Q0*value ref+c t*value far <= (a^+24)^-1*exp0 (-a).
Proof.
move=> gauss order start ap sp size0 mt rt cf values off on high.
have lp := aer_excess_domain_radius geom.
have [mn [rn [mh [rh tv]]]] := aer_excess_domain_variation geom.
have [D1 frame] := aer_excess_domain_frame geom kn flat.
have [[mp [pr _]] [[mq [rq _]] [[md [rd _]] sub]]] :=
  @aer_contact_far_height_laws R n m k S U tube Xi D curved V P W A K phi psi
    (aer_excess_domain_tube geom) (aer_excess_domain_chart geom)
    (aer_excess_domain_compact geom) (aer_excess_domain_inside geom)
    d0 W S Z1 D1 (2*k) frame q qp u threshold.
have bp := mulr_gt0 (mulr_gt0 (ltr0n R 32) ap) sp.
have [sz _ _ _] := large.
exact (@aer_excess_signed_transfer R m B1 tg y l (coord nu) (coord Ha) rho tilt ref far
  q%:R C Q0 x s a z f gauss lp (ler0n R q) (aer_excess_fixed_cost constants) order
  start sp bp sz size0 mn rn mh rh mp pr mq rq md rd sub tv mt rt cf values off on high
  aer_excess_signed_chart).
Qed.
End ExcessSignedChart.
