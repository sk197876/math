(** Federer (1969), 4.1.31(2), p. 390:
    cut a Hausdorff L1 field to an
    original open neighbourhood. The exact
    normalized zero-extension of each test
    gives the actual restricted current action.
    The cutoff is used only internally;
    no integrality of arbitrary real cutoffs
    is asserted. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentVectorCompleteness CurrentSpaces
  CurrentOpenRestriction CurrentRectifiableSourceUP CurrentRectifiableSourceOpenRestriction
  PartialLoneRestrictedMeasure CurrentCarrierTotalField HausdorffMeasure
  MeasureUP MeasureLpMembershipUP PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_source_lone_cutoff]:
    the finite local representative in the
    integer postscript of 4.1.31(2), p. 390,
    keeps every original test on O.
    Its full-Hausdorff L1 field agrees with
    the original field on O and
    is literally zero elsewhere. *)
Theorem current_rectifiable_source_lone_cutoff
    (R:realType) (h2:(1+1:R)!=0) n m
    (U O:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hO:forall x,O x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) O x)
    (hOU:O `<=` U)
    (g:R_n R n->exterior_power (R_n R n) m)
    (T:@current_space R h2 n U hU m) :
  measure_measurable (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) O ->
  is_measure_lp_function (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) 1%R
    (partial_function_total (fun x=>(g x:real_norm_metric_space
      (@current_vector_mass_real_norm R h2 n m)))) ->
  @is_current_rectifiable_source R h2 n m U hU g T ->
  exists f:R_n R n->exterior_power (R_n R n) m,
    (forall x,O x->f x=g x) /\
    (forall x,~O x->f x=0) /\
    is_measure_lp_function (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) 1%R
      (partial_function_total (fun x=>(f x:real_norm_metric_space
        (@current_vector_mass_real_norm R h2 n m)))) /\
    @is_current_rectifiable_source R h2 n m O hO f
      (@current_open_restriction R h2 n m O U hO hU hOU T).
Proof.
move=> hOMeas hLp hSource.
pose X:=R_n R n.
pose V:=exterior_power X m.
pose VN:=@current_vector_mass R h2 n m.
pose hVN:=@current_vector_mass_real_norm R h2 n m.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
have hH:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) m.
have hRestricted:=@partial_lone_restricted_measure R X V VN hVN H hH O
  (partial_function_total (fun x=>(g x:real_norm_metric_space hVN)))
  (@current_multivector_mass_separable R h2 n m) hOMeas hLp.
have [f [hOn [hOff [hFLp _]]]]:=@current_carrier_total_field R h2 n m
  H hH O hOMeas g hRestricted.
exists f;split;first exact:hOn.
split;first exact:hOff.
split;first exact:hFLp.
exact:(@current_rectifiable_source_open_restriction_agreement R h2 n m
  U O hU hO hOU g f T hSource (fun x hx=>esym (@hOn x hx))).
Qed.
