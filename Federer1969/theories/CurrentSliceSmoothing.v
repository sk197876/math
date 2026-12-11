(** Federer (1969), 4.2.1, p. 395: the fixed-radius smooth approximation of
    gamma_h o u.  The construction in [CurrentSliceSmoothingConstruction] is
    private to this module; only the existence statement is public. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLinear NormDifferentialLocalAgreement
  NormDifferentialLocal NormDifferentialDirectional NormDifferentialFiniteCalculus
  NormDifferentialLipschitzBound NormRegularity NormRegularityOperations
  NormRegularityLinearMaps NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanOneNormDifferential EuclideanScalarCoordinateMaps
  SmoothingKernelSealed SmoothingDilationSealed SmoothingKernelUP
  SmoothingDilationUP SmoothingDilationSmooth SmoothingDilationIntegral
  SmoothingDilationNonzeroRadius SmoothingConvolutionUP
  AmbientLipschitzSmoothingFamily SmoothingConvolutionLocalAgreement
  SmoothingLipschitzBound SmoothingLipschitzError
  WeightedConstantVectorIntegral EuclideanOwnNormSeparable
  EuclideanOwnNormCompleteness NormClassZeroTotalMeasurable
  NormedInvariantVectorIntegral MeasureVectorIntegralUP MeasureIntegralUP
  PartialFunctionBasic SummableRealFunctionUP EuclideanLebesgueDimensions
  EuclideanReflectionTranslation
  EuclideanDistributionMeasureContext GeometricUniformTail
  LipschitzUP LipschitzBasic LipschitzConstant
  AlternatingForms AlternatingZero CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentFormInducedNorm CurrentZeroCovectorMaps
  SmoothFunctionSpaceUP SmoothCurrentExteriorDerivative ExteriorDifferentialUP
  ExteriorDerivativeUP ExteriorDifferentialNormBound AlternatingFormUnitBounds
  CurrentSliceMass CurrentSliceRadiusMass.

From Federer Require Import CurrentSliceSmoothingConstruction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentSliceSmoothing.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT:=(current_domain R n U).
Local Notation NY0:=(@current_form_comass R h2 n 0%N).
Local Notation NY1:=(@current_form_comass R h2 n 1%N).
Local Notation E:=(@current_smooth_space R h2 n U hU 0%N).
Local Notation ev0:=(@current_smooth_value R h2 n U hU 0%N).
Local Notation ev1:=(@current_smooth_value R h2 n U hU 1%N).
Local Notation d:=(@smooth_current_exterior_derivative R h2 n 0 U hU).
Local Notation zf:=(@current_scalar_zero_form R n).
Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variables r h:R.

(** Source for [current_slice_trapezoid_smoothing_exists]: Federer 4.2.1,
    p. 395: "For each h>0 we uniformly approximate gamma_h o u by a
    sequence of functions chi_i in E^0(R^n) with spt d chi_i in
    {x: r<u(x)<r+h}, Lip(chi_i) -> Lip(gamma_h o u) <= Lip(u)/h as
    i -> oo".  The numbers cap i bound the comass of d chi_i on the band
    and tend to Lip(u)/h. *)
Theorem current_slice_trapezoid_smoothing_exists:0<h->
  exists (g:nat->E) (cap:nat->R),
    (forall delta,0<delta->exists N,forall i,(N<=i)%N->forall x:UT,
      NY0 (zf (current_slice_trapezoid h r (u (set_val x)))-
        ev0 (g i) (set_val x))<delta) /\
    (forall epsilon,0<epsilon->exists N,forall i,(N<=i)%N->
      `|cap i-metric_lipschitz_constant hLip/h|<epsilon) /\
    (forall i (x:UT),@current_slice_band R n U u r h x->
      NY1 (ev1 (d (g i)) (set_val x))<=cap i) /\
    (forall i (x:UT),~ @current_slice_band R n U u r h x->
      ev1 (d (g i)) (set_val x)=0).
Proof. exact: current_slice_smooth_approximation_exists. Qed.

End CurrentSliceSmoothing.
