(** OpenAI (2026), proof of Proposition 4.3.
    The cell estimate from lower centred estimates. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CellCentre.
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
  (M0 : T -> Hom T E) (C0 : E -> Hom E T) (curved : bool) (j : nat)
  (k1 kappa C t1 h zmax p0 : R).
Local Notation charts := (@aer_inward_signed_charts R n m S Q psi M0 j k1 zmax).
Local Notation centre q := (@aer_contact_signed_centre R n m curved j q k1 kappa C t1).
Local Notation cell W q := (@aer_contact_cell_law R n m k S A Q phi psi M0 C0
  curved j W q k1 kappa C t1 h zmax p0).
Local Notation fam q := (@aer_contact_cell_family R n m k S A Q phi psi M0 C0
  curved j q k1 kappa C t1 h zmax p0).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).

Local Lemma restore (x y d a p : R) :
    2*(x/2) <= y/2+a*(d/2)+p -> 2*x-y-a*d <= 2* p.
Proof. by rewrite [a*(d/2)]mulrA; lra. Qed.

(** Source for [aer_contact_cell_centred]: blueprint
    eq:ct:child-parameter. Shift the cell to the centre and
    halve the weight. The physical radius can only decrease. *)
Lemma aer_contact_cell_centred (W : set X) (q : nat) :
    k <= k1 -> 0 <= h -> 2*k1*h < 1 -> charts -> centre q -> cell W q.
Proof.
move=> kk hn small sys signed U tube Xi D V P geo chart cq qa cm dc dm
  surface reg y l lp le ny sub p wt F proj tilt ref nu big height
  rho w a e d u c f var test off charge high ma ie id t start price physical.
have [I [G [ci iso diff gauge]]] := @sys y l ny lp sub.
have lower : k1 = 0 \/ l+h <= exp0 (-(kappa*t)).
  case: physical=> [flat|small0]; first by left.
  by right; exact (le_trans (lerD le (lexx h)) small0).
apply: restore.
refine (@aer_contact_shifted_estimate R n m k S U tube Xi D curved V P
  W A Q phi psi M0 C0 geo chart cq qa cm dc dm y I G l ci lp sub
  j q k1 kappa C t1 h surface reg iso diff gauge kk hn small _ signed
  rho w a e d u c var test off charge high ma ie id t start price lower).
move=> x cx [z bz eqn]; apply: (height x cx).
by exists z=> //; exact (qa _ (sub _ bz)).
Qed.

End CellCentre.

Section CellFamilyCentre.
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
  (M0 : T -> Hom T E) (C0 : E -> Hom E T) (curved : bool) (j : nat)
  (k1 kappa C t1 h zmax p0 : R).
Local Notation charts := (@aer_inward_signed_charts R n m S Q psi M0 j k1 zmax).
Local Notation centre q := (@aer_contact_signed_centre R n m curved j q k1 kappa C t1).
Local Notation cell W q := (@aer_contact_cell_law R n m k S A Q phi psi M0 C0
  curved j W q k1 kappa C t1 h zmax p0).
Local Notation fam q := (@aer_contact_cell_family R n m k S A Q phi psi M0 C0
  curved j q k1 kappa C t1 h zmax p0).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).

(** Source for [aer_contact_cell_family_centred]: blueprint
    eq:ct:group-budget-sum. The normal planes of the restricted
    manifold agree with the original planes at every cell. *)
Theorem aer_contact_cell_family_centred (q : nat) :
    k <= k1 -> 0 <= h -> 2*k1*h < 1 -> charts ->
    (forall q1, (0 < q1 < q)%N -> centre q1) -> fam q.
Proof.
move=> kk hn small sys signed W x r ow da kq kd eqn q1 side.
have kb : psi @` (cb x (3*r/2)) `<=` S `&` W.
  by rewrite -eqn; move=> _ [z kz <-]; exists z=> //; exact (kd _ kz).
have old := @aer_contact_small_charts R n m x r S W Q psi M0 j k1 zmax ow kq kb sys.
exact (@aer_contact_cell_centred R n m k (S `&` W) (ob x (2*r)) (cb x (3*r/2))
  phi psi M0 C0 curved j k1 kappa C t1 h zmax p0 W q1 kk hn small old (signed _ side)).
Qed.
End CellFamilyCentre.
