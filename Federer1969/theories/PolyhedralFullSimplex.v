(** Federer (1969), 4.1.32, p. 392: the
    whole-space polyhedral generators are the actual
    opaque simplexes of 4.1.11, p. 365. The
    existing open restriction on the same open set
    leaves every current unchanged.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  CurrentSpaces CurrentEvaluation CurrentOpenRestriction
  SmoothTestSpaces SmoothTestEvaluation PolyhedralCurrentGenerators
  OrientedSimplexCurrentSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [polyhedral_full_simplex]: on the full
    Euclidean source, the 4.1.22 generator is exactly
    the original simplex current, as used in the
    proof of Federer 4.1.32, p. 392. This
    identifies actual current values, not a new simplex
    construction. Degenerate vertices are retained. *)
Theorem polyhedral_full_simplex (R:realType) (h2:(1+1:R)!=0) n m
    (v:'I_m.+1->R_n R n):
  @open_oriented_simplex_current R h2 n m (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x) v=
    @OrientedSimplexCurrent.value R h2 n m v.
Proof.
pose X:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose Full:=fun _:X=>True.
pose hFull:=fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x.
apply:(@current_values_extensional R h2 n m Full hFull)=>phi.
rewrite /open_oriented_simplex_current current_open_restriction_evaluation.
congr (@current_value R h2 n Full hFull m
  (@OrientedSimplexCurrent.value R h2 n m v) _).
apply:(smooth_test_values_extensional (@current_smooth_space_laws R h2 n Full hFull m))=>x hx.
exact:current_open_test_extension_values.
Qed.
