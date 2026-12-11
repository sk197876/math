(** Federer (1969), 4.3.8 (3), p. 444 (statement) and p. 445 (proof):
    "|zeta(x)| = |xi(x)|, zeta(x) is simple and ker ap Df(x) is the
    vectorsubspace of R^nu associated with zeta(x) whenever zeta(x) !=
    0", the three conclusions together.

    The three conclusions are proved in SliceRectifiableZetaNorm.v,
    SliceRectifiableZetaSimple.v and SliceRectifiableZetaKernel.v.

    Divergence (degree zero), as in SliceRectifiableZetaSimple.v: the
    library's [simple] is literal; in degree zero it means being the
    empty product 1 (SimpleZeroDegree.v).  For m = n the value
    zeta(x) = +-c is a nonzero scalar, literally simple only when it
    equals 1.  Hence [federer_4_3_8_3] assumes 0 < k = m-n.
    [federer_4_3_8_3_scaled] states (3) in every degree, with
    "zeta(x) is simple" read as "zeta(x) is a nonzero multiple of a
    simple (m-n)-vector"; this mirrors the library's auxiliary
    predicate [scaled_simple_covector] of 1.6.3
    (ScaledSimpleCovectors.v), for which no vector counterpart
    exists. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom ModuleQuotient GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLinearMaps ExteriorGrading ExteriorNorm
  FiniteExteriorPowers AlternatingForms AlternatingDual LeftInterior
  AssociatedSubspace MapSliceBallForm SliceRectifiableDifferential
  SliceRectifiableZeta SliceRectifiableZetaNorm SliceRectifiableZetaSimple
  SliceRectifiableKernelAlgebra SliceRectifiableZetaKernel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section SliceRectifiableZetaThree.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation EN d z:=(exterior_norm (euclidean_two_nonzero R)
  (@euclidean_inner_productP R d) z).
Variable xi:X->exterior_power X (k+n).
Variable F:X->Y.
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).
Local Notation Df x:=(hom_as_linear (slice_rectifiable_differential xi F x)).

(** Source for [federer_4_3_8_3]: "|zeta(x)| = |xi(x)|, zeta(x) is
    simple and ker ap Df(x) is the vectorsubspace of R^nu associated
    with zeta(x) whenever zeta(x) != 0", Federer 4.3.8 (3), p. 444.
    Direct formalisation of (3) in positive degree m-n = k
    (divergence recorded in the header). *)
Theorem federer_4_3_8_3 x:(0<k)%N->zeta x!=0->
  EN N (zeta x)=EN N (xi x)/\simple (zeta x)/\
  forall v,FedererSimple.T (zeta x) v<->FedererSimple.T (xi x) v/\Df x v=0.
Proof.
move=>hk hz;split;first exact:federer_4_3_8_3_norm.
by split;[exact:federer_4_3_8_3_simple|exact:federer_4_3_8_3_kernel].
Qed.

(** Source for [federer_4_3_8_3_scaled_simple]: "zeta(x) is simple
    ... whenever zeta(x) != 0", Federer 4.3.8 (3), p. 444, read in
    every degree m-n = k >= 0 as "zeta(x) is a nonzero multiple of a
    simple (m-n)-vector" (degree-zero reading, see the header).
    Local correction of the degree-zero case. *)
Lemma federer_4_3_8_3_scaled_simple x:zeta x!=0->
  exists (c:R) (eta:exterior_power X k),
    c!=0/\simple eta/\zeta x=c*:eta.
Proof.
move=>hz.
have [c [t ht]]:exists (c:R) (t:k.-tuple X),zeta x=c*:e_lambda idfun t.
  apply:slice_rectifiable_scaled_product.
  have [k0|hk]:=posnP k;[by right|left].
  exact:federer_4_3_8_3_simple.
exists c,(e_lambda idfun t);split;last by split=>//;exists t.
by apply/eqP=>h0;move:hz;rewrite ht h0 scale0r eqxx.
Qed.

(** Source for [federer_4_3_8_3_scaled]: "|zeta(x)| = |xi(x)|, zeta(x)
    is simple and ker ap Df(x) is the vectorsubspace of R^nu
    associated with zeta(x) whenever zeta(x) != 0", Federer 4.3.8
    (3), p. 444, in every degree m-n = k >= 0, with the degree-zero
    reading of "simple" (header).  Local correction of the
    degree-zero case. *)
Theorem federer_4_3_8_3_scaled x:zeta x!=0->
  EN N (zeta x)=EN N (xi x)/\
  (exists (c:R) (eta:exterior_power X k),
    c!=0/\simple eta/\zeta x=c*:eta)/\
  forall v,FedererSimple.T (zeta x) v<->FedererSimple.T (xi x) v/\Df x v=0.
Proof.
move=>hz;split;first exact:federer_4_3_8_3_norm.
split;[exact:federer_4_3_8_3_scaled_simple|exact:federer_4_3_8_3_kernel].
Qed.

End SliceRectifiableZetaThree.
