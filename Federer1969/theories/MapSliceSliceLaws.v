(** Federer (1969), 4.3.1, p. 437: the first properties of the slices.

    "Clearly spt <T,f,y> c f^-1{y} cap spt T, d<T,f,y> = (-1)^n <dT,f,y>
    if m > n, ... whenever <T,f,y> exists."  The support inclusion holds
    because, for psi with spt psi off f^-1{y} cap spt T, the values
    [T restricted f^# [B(y,rho) ^ Omega]](psi) vanish for all small rho
    (4.3.1, p. 435-436); the boundary formula follows from "(T
    restricted f^# phi)(d sigma) = (-1)^n ((dT) restricted f^#
    phi)(sigma)" (p. 436) by passing to the limit.  The existence of
    <dT,f,y> is part of the conclusion. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms AlternatingPairing PairingLinear CovectorProducts
  ExteriorDeterminant EuclideanCoordinateForms CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentMultivectorDual MultivectorDualUP
  MultivectorDualSealed CurrentDensityAction FlatCurrentsUP
  CompactSummableFieldUP CompactSummableFieldSealed CompactSummableFieldLaws
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanBallVolume EuclideanClosedBallVolume BaireFunctions
  ClosedCharacteristicBaire BairePostcomposition NormMetricScaleContinuity
  MetricClosedBalls CharacteristicFunctionUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasureIntegralUP
  SummableRealFunctionUP MeasureIntegralUniqueness MeasureSubsetIntegral
  HomogeneousAnnulusPolar PartialFunctionUP ExtendedRealOrderTopology
  LocalAbsoluteIntegrability SummablePrimitiveDifferentiation
  MeasureDerivationContext CenteredBallRelations CoveringRelationLimits
  MeasureMeanFunction MeasureDifferentiation BallIntegralQuotientLimitUP
  CoveringBallIntegralQuotientLimit
  CurrentLipschitzLebesgueActionLebesguePoints RealMetricBackground ComassUP
  Comass TopExteriorNorm CurrentSimpleVectorEuclideanNorm
  EuclideanTopCurrentMass ExteriorFrameUnitNorm ExteriorNorm
  CurrentZeroCovectorMaps CurrentDiracDensity GradedComponents
  SimpleZeroDegree ExteriorAlgebra ExteriorPowers FiniteExteriorPowers
  ExteriorQuotient FiniteCoordinates AlternatingZero MapSliceTopAction
  NormClassZeroTopology OpenLocalLipschitzCompact LipschitzUP SmoothCompactSet
  SmoothFunctionTopology SmoothFunctionSeminormFamily
  SmoothDerivativeSeminormUP SmoothTestSpaces CurrentMassSealed
  CurrentMassBasic CurrentMassRepresentation CurrentFiniteMassRepresentation
  CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentRadonSupport CurrentBoundary
  CurrentTestExteriorDerivative FlatCurrentBoundary FlatCurrentFinite
  CurrentFlatNorm CurrentFlatFormSeminormLaws CurrentFlatDualSeminormSealed
  CurrentFlatDualSeminormBasic CurrentFlatMinimum
  FlatCurrentAttainedFlatFilling MeasureSplit SummableRealArithmetic
  MeasureIntegralComparison MeasureCharacteristicIntegral
  PartialExtendedOrderLoci RadonMeasureUP BorelRegularMeasureUP
  TopologicalBorel IsotropyGroupTopology MeasurePushforward
  MeasureBinaryAddition BorelRegularMeasureAddition
  CompactSupportedPushforwardRegularity MetricSubsetBackground
  RadonBorelRegularity MapSliceImage MapSliceMassBound MapSliceFlatBound
  MapSliceBallForm MapSliceCurrent MapSliceLimitExtension CurrentEvaluation
  CurrentPointEvaluation MapSliceDensityMeasure NormOpenTopology
  NormClosureBalls NormClassOneUP DirectedSeminormTopology
  SmoothFunctionSupport FunctionalSupportUP CurrentSupportGeometry
  CurrentSupportAgreement CurrentTestOutside CurrentTestFormProduct
  CurrentContraction CurrentBoundarySupport CurrentFlatLipschitzPushforwardUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentCompactSmoothApproximation MeasureConullZeroIntegral TensorUP
  Bilinear AlternatingProduct ScalarCoefficients MapSliceSupport
  MapSliceCurrentLaws MapSliceDefinition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceSliceLaws.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation Fn k T hT:=
  (@map_slice_functional R h2 N n k U hU f hLocal T hT).
Local Notation quotient k T hT y r:=
  (@map_slice_ball_quotient R h2 N n k U hU f hLocal T hT y r).
Local Notation slice_at k T hT y Z:=
  (@is_map_slice_at R h2 N n k U hU f hLocal T hT y Z).
Local Notation slice k T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation tsupport d:=(@current_test_support R h2 N d U hU).
Local Notation support d:=(@current_support R h2 N U hU d).
Local Notation dT j:=(@current_test_exterior_derivative R h2 N j U hU).
Local Notation phi y r:=(@map_slice_ball_form R h2 n y r).
Local Notation alpha:=(euclidean_unit_ball_volume R n).

(** Source for [map_slice_at_proof_independent]: <T,f,y> depends only
    on T, Federer 4.3.1, p. 437.  Supporting lemma: the flatness proof
    of T does not matter. *)
Lemma map_slice_at_proof_independent k (T:C (k+n)) (hT hT':flat (k+n) T)
    (y:Y) (Z:C k):
  slice_at k T hT y Z->slice_at k T hT' y Z.
Proof.
move=>hZ psi;have h:=hZ psi.
move=>e he;have[d [hd hD]]:=h e he;exists d;split=>// r hr hrd.
rewrite (@map_slice_ball_quotient_value R h2 N n k U hU f hLocal T hT').
rewrite -(@map_slice_functional_current_independent R h2 N n k U hU f hLocal
  T T hT hT' (phi y r) psi (erefl _)).
rewrite -(@map_slice_ball_quotient_value R h2 N n k U hU f hLocal T hT).
exact:hD.
Qed.

(** Source for [map_slice_at_vanish]: if [T restricted f^# [B(y,rho) ^
    Omega]](psi) = 0 for all small rho > 0, then <T,f,y>(psi) = 0,
    Federer 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_at_vanish k (T:C (k+n)) (hT:flat (k+n) T) (y:Y) (Z:C k)
    (psi:DT k) (d:R):
  slice_at k T hT y Z->0<d->
  (forall r:R,0<r->r<d->Fn k T hT (phi y r) psi=0)->value k Z psi=0.
Proof.
move=>hZ hd hD;apply:(map_slice_radial_limit_unique (hZ psi))=>e he.
exists d;split=>// r hr hrd.
by rewrite map_slice_ball_quotient_value hD// mulr0 subr0 normr0.
Qed.

(** Source for [federer_4_3_1_slice_support]: "Clearly spt <T,f,y> c
    f^-1{y} cap spt T ... whenever <T,f,y> exists", Federer 4.3.1,
    p. 437.  Direct formalisation. *)
Theorem federer_4_3_1_slice_support k (T:C (k+n)) (hT:flat (k+n) T) (y:Y)
    (Z:C k):
  slice_at k T hT y Z->support k Z `<=` f @^-1` [set y] `&` support (k+n) T.
Proof.
move=>hZ x hx.
have hxU:U x:=hx.1.
have hAnnihilate:forall W:set X,norm_open_family hNX W->
    (forall psi:DT k,tsupport k psi `<=` W->exists d:R,0<d /\
      forall r:R,0<r->r<d->Fn k T hT (phi y r) psi=0)->~W x.
  move=>W hW hZero hWx;apply:hx.2;exists W;split=>//;split=>// psi hPsi.
  have[d [hd hD]]:=hZero psi hPsi.
  exact:(map_slice_at_vanish hZ hd hD).
split.
- apply:contrapT=>hNot.
  pose delta:=NY (y-f x).
  have hdelta:0<delta.
    rewrite lt0r (real_seminorm_nonnegative hNY.1) andbT.
    apply/eqP=>h0;apply:hNot;apply/esym/eqP;rewrite -subr_eq0.
    by apply/eqP;exact:hNY.2.
  have he:0<delta/2 by rewrite divr_gt0// ltr0n.
  have[_ hCont]:=@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY
    U f hU hLocal x hxU.
  have[d [hd hD]]:=hCont _ he.
  apply:(hAnnihilate [set z|NX (z-x)<d]).
  + exact:(@seminorm_family_ball_open R X unit (fun _=>NX)
      (norm_open_family hNX) (norm_single_seminorm_directed hNX)
      (norm_open_family_seminorm_laws hNX) tt x d).
  + move=>psi hPsi;exists (delta/2);split=>// r hr hrd.
    apply:(@map_slice_functional_preimage_vanish R h2 N n k U hU f hLocal
      T hT (phi y r) psi (map_slice_ball_form_baire h2 y r))=>z hz.
    have h:=hD (z-x);rewrite addrC subrK in h.
    have hfz:=h hz.1 (hPsi z hz).
    rewrite /map_slice_ball_form;case:pselect=>// hBall.
    exfalso;move:hBall;rewrite /metric_closed_ball /=.
    rewrite real_norm_metric_distanceE=>hle.
    have hTri:=real_seminorm_triangle hNY.1 (y-f z) (f z-f x).
    rewrite addrA subrK -/delta in hTri.
    have:delta<=r+delta/2.
      apply:(le_trans hTri);apply:lerD=>//;exact:ltW.
    have:r+delta/2<delta/2+delta/2 by rewrite ltrD2r.
    rewrite -splitr;move=>h1 h2';have:=le_lt_trans h2' h1.
    by rewrite ltxx.
  + by rewrite /= subrr (real_seminorm_zero hNX.1).
- apply:contrapT=>hNo.
  have[W [[hW hWT] hWx]]:exists W,
      @smooth_functional_annihilation_open R X (A_m X R^o (k+n)) NX hNX U
        (DT (k+n)) (@current_test_value R h2 N U hU (k+n))
        (@current_value R h2 N U hU (k+n) T) W /\ W x.
    by apply:contrapT=>hNone;apply:hNo;split.
  apply:(hAnnihilate W hW _ hWx)=>psi hPsi.
  exists 1;split=>// r _ _.
  apply:(@map_slice_functional_disjoint_zero R h2 N n k U hU f hLocal T hT
    (phi y r) psi (map_slice_ball_form_baire h2 y r))=>z hz hzPsi.
  by apply:hz.2;exists W;split=>//;exact:hPsi.
Qed.

(** Source for [federer_4_3_1_slice_boundary]: "d<T,f,y> = (-1)^n
    <dT,f,y> if m > n ... whenever <T,f,y> exists", Federer 4.3.1,
    p. 437.  Direct formalisation with m = j + 1 + n: if <T,f,y> = Z
    exists, then <dT,f,y> exists and equals (-1)^n dZ. *)
Theorem federer_4_3_1_slice_boundary j (T:C (j.+1+n)) (hT:flat (j.+1+n) T)
    (hB:flat (j+n) (bd (j+n) T)) (y:Y) (Z:C j.+1):
  slice_at j.+1 T hT y Z->
  slice_at j (bd (j+n) T) hB y ((-1)^+n*:bd j Z) /\
  bd j Z=(-1)^+n*:slice j (bd (j+n) T) hB y.
Proof.
move=>hZ.
have hS:slice_at j (bd (j+n) T) hB y ((-1)^+n*:bd j Z).
  move=>sigma e he;have[d [hd hD]]:=hZ (dT j sigma) e he.
  exists d;split=>// r hr hrd.
  rewrite (@map_slice_ball_quotient_value R h2 N n j U hU f hLocal).
  rewrite current_value_scale current_boundary_evaluation.
  rewrite (@map_slice_functional_current_independent R h2 N n j U hU f hLocal
    _ _ hB (@map_slice_boundary_flat R h2 N n j U hU T hT) (phi y r) sigma
    (erefl _)).
  have hE:=@map_slice_functional_boundary R h2 N n j U hU f hLocal T hT
    (phi y r) sigma.
  have hE':Fn j (bd (j+n) T) (@map_slice_boundary_flat R h2 N n j U hU T hT)
      (phi y r) sigma=(-1)^+n*Fn j.+1 T hT (phi y r) (dT j sigma).
    by rewrite hE mulrA -exprMn mulrNN mulr1 expr1n mul1r.
  rewrite hE' mulrCA -mulrBr normrM normrX normrN1 expr1n mul1r.
  rewrite -(@map_slice_ball_quotient_value R h2 N n j.+1 U hU f hLocal).
  exact:hD.
split=>//.
rewrite (map_slice_at_eq hS) scalerA -exprMn mulrNN mulr1 expr1n.
by rewrite scale1r.
Qed.
End MapSliceSliceLaws.
