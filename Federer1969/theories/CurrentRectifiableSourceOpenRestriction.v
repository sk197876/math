(** Federer (1969), 4.1.31(2), p.390:
    an actual ambient Hausdorff density action
    restricts to every original open subdomain.
    Coefficients need agree only on that subdomain;
    the actual normalized test is zero elsewhere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentCoefficientNorms
  CurrentSpaces CurrentOpenRestriction CurrentSupportGeometry
  CurrentTestSupportValueZero CurrentRectifiableSourceUP
  MeasureIntegralUP SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_source_open_restriction_agreement]:
    the actual source under open restriction
    may use any coefficient field agreeing
    on the original smaller domain. This
    constructs no new current or representation.
    See Federer 4.1.31(2), p. 390. *)
Theorem current_rectifiable_source_open_restriction_agreement
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U O : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hO : forall x,O x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) O x)
    (hOU : O `<=` U)
    (g h : R_n R n->exterior_power (R_n R n) m)
    (T : @current_space R h2 n U hU m) :
  @is_current_rectifiable_source R h2 n m U hU g T ->
  (forall x,O x->g x=h x) ->
  @is_current_rectifiable_source R h2 n m O hO h
    (@current_open_restriction R h2 n m O U hO hU hOU T).
Proof.
move=> hT hOn phi.
pose X := R_n R n.
pose extension := @current_open_test_extension R h2 n m O U hO hU hOU.
have hOriginal := hT (extension phi).
have hValues :
    (fun x=>pairing (g x) (@current_test_value R h2 n U hU m (extension phi) x))=
    (fun x=>pairing (h x) (@current_test_value R h2 n O hO m phi x)).
  apply: funext=> x; rewrite current_open_test_extension_values.
  case: (pselect (O x))=> hx; first by rewrite (@hOn x hx).
  have hSupport : @current_test_support R h2 n m O hO phi `<=` O.
    by move=> y hy; exact: hy.1.
  rewrite (@current_test_value_outside_support_bound R h2 n m O hO
    phi O hSupport x hx).
  by rewrite !(bil0r (@pairing_bilinear R X R^o m)).
rewrite hValues in hOriginal.
rewrite current_open_restriction_evaluation; exact: hOriginal.
Qed.

(** Source for [current_rectifiable_source_open_restriction]:
    the unchanged full coefficient field is
    an actual source for the original
    restricted current, supporting the same
    open overlap argument.
    See Federer 4.1.31(2), p. 390. *)
Theorem current_rectifiable_source_open_restriction
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U O : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hO : forall x,O x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) O x)
    (hOU : O `<=` U)
    (g : R_n R n->exterior_power (R_n R n) m)
    (T : @current_space R h2 n U hU m) :
  @is_current_rectifiable_source R h2 n m U hU g T ->
  @is_current_rectifiable_source R h2 n m O hO g
    (@current_open_restriction R h2 n m O U hO hU hOU T).
Proof.
move=> hT; exact: (@current_rectifiable_source_open_restriction_agreement R h2 n m
  U O hU hO hOU g g T hT (fun _ _=>erefl _)).
Qed.
