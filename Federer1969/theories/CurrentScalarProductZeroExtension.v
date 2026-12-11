(** Federer (1969), 4.1.28, p. 385:
    the original scalar test product commutes with
    zero extension from U to an ambient open
    target. This pointwise test identity supports
    application of 4.1.25 to the original U,
    without extending a nonsmooth pullback. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms AlternatingProduct ScalarCoefficients CurrentSpaces
  CurrentOpenRestriction CurrentTestFormProduct SmoothFunctionSpaceUP
  SmoothTestSpaces SmoothTestEvaluation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_scalar_product_zero_extension]:
    the actual compact tests used for support
    trimming in 4.1.28, p. 385, agree
    both on the original domain and on
    its complement. *)
Theorem current_scalar_product_zero_extension
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U V : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hV : forall x, V x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) V x)
    (hUV : forall x, U x -> V x)
    (gamma : @current_test_space R h2 n U hU 0%N)
    (phi : @current_test_space R h2 n U hU m) :
  @current_test_form_product R h2 n 0%N m V hV
    (smooth_test_inclusion (@current_smooth_space_laws R h2 n V hV 0%N)
      (@current_open_test_extension R h2 n 0%N U V hU hV hUV gamma))
    (@current_open_test_extension R h2 n m U V hU hV hUV phi)=
  @current_open_test_extension R h2 n m U V hU hV hUV
    (@current_test_form_product R h2 n 0%N m U hU
      (smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU 0%N) gamma) phi).
Proof.
apply: (smooth_test_values_extensional (@current_smooth_space_laws R h2 n V hV m))=> x hxV.
change (@current_test_value R h2 n V hV m
  (@current_test_form_product R h2 n 0%N m V hV
    (smooth_test_inclusion (@current_smooth_space_laws R h2 n V hV 0%N)
      (@current_open_test_extension R h2 n 0%N U V hU hV hUV gamma))
    (@current_open_test_extension R h2 n m U V hU hV hUV phi)) x =
  @current_test_value R h2 n V hV m
    (@current_open_test_extension R h2 n m U V hU hV hUV
      (@current_test_form_product R h2 n 0%N m U hU
        (smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU 0%N) gamma) phi)) x).
rewrite (@current_test_form_product_values R h2 n 0%N m V hV _ _ x hxV).
change (form_wedge h2 (scalar_bilinear R)
  (@current_test_value R h2 n V hV 0%N
    (@current_open_test_extension R h2 n 0%N U V hU hV hUV gamma) x)
  (@current_test_value R h2 n V hV m
    (@current_open_test_extension R h2 n m U V hU hV hUV phi) x) =
  @current_test_value R h2 n V hV m
    (@current_open_test_extension R h2 n m U V hU hV hUV
      (@current_test_form_product R h2 n 0%N m U hU
        (smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU 0%N) gamma) phi)) x).
rewrite !current_open_test_extension_values.
case: (pselect (U x))=> hxU.
- exact: (esym (@current_test_form_product_values R h2 n 0%N m U hU
    (smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU 0%N) gamma)
    phi x hxU)).
- have hScalar : @current_test_value R h2 n U hU 0%N gamma x=0.
    exact: (smooth_test_value_outside (@current_smooth_space_laws R h2 n U hU 0%N) gamma hxU).
  rewrite hScalar.
  rewrite (bil0l (@form_wedge_bilinear R h2 (R_n R n) R^o
    (fun a b => a*b) (scalar_bilinear R) 0%N m)).
  symmetry; exact: (smooth_test_value_outside (@current_smooth_space_laws R h2 n U hU m) _ hxU).
Qed.
