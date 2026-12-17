(** Federer (1969), 4.3.14, p. 452: orientation of an
    arbitrary current is preserved by every positive
    dilation about the origin. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [is_oriented_current_cone]: the definition
    of Federer 4.3.14, p. 452, using the smooth dilation
    image of 4.1.18, p. 374. *)
Definition is_oriented_current_cone (R : realType) (h2 : (1+1:R)!=0) n m
    (T : @current_space R h2 n setT
      (fun x _ => @norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) m) : Prop :=
  forall r (hr : 0 < r), @current_dilation R h2 n m r hr T = T.
