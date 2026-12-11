(** Federer (1969), 4.1.30, pp. 387–388:
    the original Hausdorff-density action commutes with
    restriction to open
    source neighbourhoods. Reindexing one compact carrier
    does not change any field hypothesis. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingPairing CurrentSpaces
  CurrentOpenRestriction SmoothCompactSet CurrentRectifiableFieldUP
  CurrentRectifiableSourceUP MeasureUP MeasureIntegralUP
  HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_field_compact_reindex]: the
    original compact carrier of xi in 4.1.30,
    p. 387, can be viewed inside another
    open ambient domain without changing the field.
    The carrier equality is an index adapter only. *)
Theorem current_rectifiable_field_compact_reindex (R:realType)
    (h2:(1+1:R)!=0) n m (U V:set (R_n R n))
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (L:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) V)
    (xi:R_n R n->exterior_power (R_n R n) m):
  smooth_compact_carrier K=smooth_compact_carrier L->
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_current_rectifiable_field R h2 n m V L xi.
Proof.
move=>hCarrier hXi;constructor.
- exact:current_rectifiable_field_measurable hXi.
- exact:current_rectifiable_field_summable hXi.
- move=>x hOutside;apply:(current_rectifiable_field_outside hXi).
  by rewrite hCarrier.
- exact:current_rectifiable_field_rectifiable hXi.
- exact:current_rectifiable_field_tangent hXi.
Qed.

(** Source for [current_rectifiable_source_open_restriction]: open
    restriction retains the original action integral in
    4.1.30, pp. 387–388. The existing test
    extension is literal zero extension, so this
    statement holds without compactness or normality of T. *)
Theorem current_rectifiable_source_open_restriction (R:realType)
    (h2:(1+1:R)!=0) n m (U V:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hV:forall x,V x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) V x)
    (hUV:forall x,U x->V x)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (T:@current_space R h2 n V hV m):
  @is_current_rectifiable_source R h2 n m V hV xi T->
  @is_current_rectifiable_source R h2 n m U hU xi
    (@current_open_restriction R h2 n m U V hU hV hUV T).
Proof.
move=>hT phi;rewrite current_open_restriction_evaluation.
have hAction:=hT (@current_open_test_extension R h2 n m U V hU hV hUV phi).
have hValues : (fun x => pairing (xi x) (@current_test_value R h2 n V hV m
    (@current_open_test_extension R h2 n m U V hU hV hUV phi) x)) =
    (fun x => pairing (xi x) (@current_test_value R h2 n U hU m phi x)).
  apply: funext=> x; by rewrite current_open_test_extension_values.
by rewrite -hValues.
Qed.
