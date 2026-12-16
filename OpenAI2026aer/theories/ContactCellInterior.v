(** OpenAI (2026), proof of Proposition 4.3.
    The cell estimate from lower estimates on inherited charts. *)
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
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartRestriction InwardOpenSurface OpenTube TiltBlock ShapeTrace.
From Federer Require Import MeasureRestriction NormClassOneRestriction
  NormDifferentialLocal NormLinearDomainLaws NormBoundedLinearTopology
  NormMetric InnerNearestUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import CoveringFamilyUP EuclideanBallVolume
  EuclideanLebesgueDimensions MeasureBasic NormDifferentialDirectional.
From OpenAI2026aer Require Import InwardScalarCells InwardSelection ChartVariation
  DilationChart DilationMetric DilationFamily DilationRoom SelectionBounds
  SelectionLaws DensityCount ContactGroupInteger.
From Federer Require Import InnerConvex RealExponentialUP RealExponentialSealed.
From OpenAI2026aer Require Import InwardSignedWeight InwardCellCharts
  ContactSignedCentre ContactShiftedEstimate ContactGroupVariation
  ChartPullback MassExcess SignedExcessRates.
From OpenAI2026aer Require Import ContactSmallRoom ContactCellLaw.
From Federer Require Import RealExponentialLaws MeasureBinaryAddition.
From OpenAI2026aer Require Import ContactInterior ContactInteriorRestriction
  InwardHigher InwardSignedCentre InwardSignedEstimate TotalVariation SelectionMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CellInterior.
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
Variables (k : R) (S : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T) (curved : bool) (j q : nat)
  (kappa C t1 h zmax p0 : R).
Local Notation interior d := (@aer_contact_signed_interior R n m curved j d k kappa C t1).
Local Notation family := (@aer_contact_cell_family R n m k S A Q phi psi M0 C0
  curved j q k kappa C t1 h zmax p0).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation rate := (@aer_signed_rate R).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).

Local Lemma strict (l : R) : 0 < l -> 4* l < 5* l /\ 4* l < 4*(5* l).
Proof. by move=> lp; split; lra. Qed.

Local Lemma relax (x y : R) : 0 <= y -> x <= y -> x <= 2*y.
Proof. by lra. Qed.

(** Source for [aer_contact_cell_family_interior]: blueprint
    eq:ct:child-parameter and eq:sx:signed:physical. Keep the
    original coordinates and the original physical scale. The
    closed ball used by Theorem 3.1 lies in both of the open
    balls used to estimate the mass and the energy. *)
Theorem aer_contact_cell_family_interior :
    0 <= h -> Q `<=` cb 0 (4* p0) ->
    cls A psi j k -> aer_contact_interior_reference A psi k ->
    aer_contact_interior_metric A psi k ->
    aer_inward_normal_gauge S A psi j k ->
    (forall d, (0 < d < q)%N -> interior d) -> family.
Proof.
move=> hn sub0 high ref0 bound gauge signed W x r ow da kq kd eqn q1 side
  U tube Xi D V P geo chart ck ka cm dc dm surface reg
  y l lp parent ny sub p wt F proj tilt ref nu big height rho w a e d u c f
  var test off charge cost ma ie id t start price physical.
have od := @metric_open_ball_open R Y x (2*r).
have cv : is_inner_convex (ob x (2*r)).
  have same : ob x (2*r) = [set z : T | NT (z-x) < 2*r].
    by apply: funext=> z; rewrite /metric_open_ball /= (metric_sym x) inner_metric_distanceE.
  rewrite same; exact (@norm_open_ball_convex R T NT GT x (2*r)).
have ref1 := @aer_contact_interior_reference_restrict R n m A (ob x (2*r))
  psi k od da ref0.
have [high1 bound1] := @aer_contact_interior_derivatives R n m A (ob x (2*r))
  psi j k od da high bound.
have frame := @aer_contact_interior_gauge R n m S W A (ob x (2*r))
  psi j k ow od da eqn gauge.
have ht z (uz : U z) (sz : measure_support wt z) : N (z-p z) <= h.
  apply: (height z (conj uz sz)).
  by rewrite eqn; exact (aer_tube_range tube uz).
have keep : cb y (4* l) `<=` ob y (5* l).
  move=> z near; exact (le_lt_trans near (strict lp).1).
have fit := subset_trans keep sub.
have whole := subset_trans fit (subset_trans kq sub0).
have local0 := @signed q1 side (S `&` W) U W (ob x (2*r)) (cb x (3*r/2))
  phi psi tube Xi D V P rho p0 h y l surface geo chart ow od cv eqn ck ka
  reg high1 ref1 bound1 frame var hn ht parent whole.
have [mn [rn [mh [rh full]]]] := var.
have mv := aer_total_measure full.
have [mt _] := aer_selection_energy tube geo.
have inc : psi @` (cb y (4* l)) `<=` big.
  move=> _ [z near <-]; exists z=> //; exact (le_lt_trans near (strict lp).2).
have size : (rho (cb y (4* l)%R) +
    (tilt (psi @` (cb y (4* l)%R)) + ref (psi @` (cb y (4* l)%R))) <=
    (exp0 (-t)* l^+m)%:E)%E.
  apply: (le_trans (leeD (le_trans (measure_mono mv keep) charge)
    (le_trans (measure_mono mt inc) cost))).
  by rewrite -EFinD lee_fin addrC; rewrite mulrDl mul1r in price.
apply: relax.
- apply: mulr_ge0; last exact (ltW (exprn_gt0 m lp)).
  by apply: mulr_ge0; exact (ltW (real_exponential_positive (@RealExponential.laws R) _)).
refine (local0 lp fit t start size physical w (2*a-e) d test _ id).
by exists a,e.
Qed.
End CellInterior.
