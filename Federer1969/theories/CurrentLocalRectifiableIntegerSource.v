(** Federer (1969), 4.1.31(2), p. 390:
    use the original locally rectifiable
    germ definition and the positive-degree
    characterization of 4.1.28, pp. 385–386.
    Finite mass and compactness belong to
    the internally selected representative, not
    to the original locally rectifiable current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentMassSealed Hom Bilinear RealNormUP NormOpenTopology NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms CurrentCoefficientNorms CurrentSpaces CurrentPointEvaluation
  CurrentSupportGeometry FunctionalSupportUP IntegralCurrentClassesUP RectifiableCurrentBasic
  CurrentLipschitzCompactImage RectifiableIntegerTangentEquivalence
  IntegerTangentDensityIntegerMassSource CurrentRectifiableSourceUP
  HausdorffMeasure RectifiableSetUP MeasureUP MeasureAlmostUP MeasureLpMembershipUP
  PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LocalRectifiableIntegerSource.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation m:=j.+1.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation H:=(@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Local Notation V:=(exterior_power X m).
Local Notation VN:=(@current_vector_mass R h2 n m).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 n m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation DT:=(@current_test_space R h2 n U hU m).
Local Notation action:=(@current_value R h2 n U hU m).

(** Source for [current_local_rectifiable_integer_source]:
    near each original point, a locally
    rectifiable current has an actual global
    representative with a finite rectifiable
    Hausdorff L1 source and natural scalar
    mass almost everywhere. This is an
    auxiliary local choice, with no uniform
    compact or mass hypothesis on T.
    See Federer 4.1.31(2), p. 390. *)
Theorem current_local_rectifiable_integer_source (T:C) x:
  @is_locally_rectifiable_current R h2 n U hU m T -> U x ->
  exists S:C,exists W:set X,exists A:set X,exists g:X->V,
    @open XT W /\ W x /\
    (forall phi:DT,@current_test_support R h2 n m U hU phi `<=` W ->
      action S phi=action T phi) /\
    (@CurrentMass.value R h2 n m U hU S< +oo)%E /\
    measure_measurable H A /\
    @is_measure_m_rectifiable R (inner_metric_space (@euclidean_inner_productP R n)) H m A /\
    (forall y,~A y->g y=0) /\
    is_measure_lp_function H 1%R
      (partial_function_total (fun y=>(g y:real_norm_metric_space hVN))) /\
    @is_current_rectifiable_source R h2 n m U hU g S /\
    measure_almost_everywhere H [set y|exists q:nat,VN (g y)=q%:R].
Proof.
move=>hLocal hUx.
have [S [[K hSK] hNot]]:=@hLocal x hUx.
have hS:@is_rectifiable_current R h2 n U hU m S by exists K.
have hCompact:=@flat_supported_current_compact R h2 n m U hU K S
  (@rectifiable_current_flat_supported R h2 n m U hU K S hSK).
have hInteger:=(@rectifiable_integer_tangent_equivalence R h2 n m U hU S
  (ltn0Sn j) hCompact).1 hS.
have [A [g [hA [hRect [hOff [hLp [hSource hNatural]]]]]]]:=
  @integer_tangent_density_integer_mass_source R h2 n m U hU S hInteger.
have hZero:exists W:set X,
    @smooth_functional_annihilation_open R X (A_m X R^o m) NX hNX U DT
      (@current_test_value R h2 n U hU m) (action (T-S)) W /\ W x.
  apply:contrapT=>hNone;apply:hNot.
  by split.
have [W [[hW hAnnihilation] hWx]]:=hZero.
have hAgree phi:@current_test_support R h2 n m U hU phi `<=` W ->
    action S phi=action T phi.
  move=>hPhi.
  have hValue:=hAnnihilation phi hPhi.
  change (@current_value R h2 n U hU m (T-S) phi=0) in hValue.
  have hDifference:action T phi-action S phi=0.
    rewrite -(linB (hom_linear (@current_point_evaluation R h2 n m U hU phi))).
    exact:hValue.
  symmetry;apply/eqP;rewrite -subr_eq0;exact/eqP.
exists S,W,A,g;split;first exact:hW.
split;first exact:hWx.
split;first exact:hAgree.
split;first exact:(@rectifiable_current_finite_mass R h2 n m U hU K S hSK).
split;first exact:hA.
split;first exact:hRect.
split;first exact:hOff.
split;first exact:hLp.
by split.
Qed.
End LocalRectifiableIntegerSource.
