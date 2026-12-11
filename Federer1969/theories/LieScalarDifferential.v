(** Federer (1969), 4.1.34, p. 394: the original
    scalar differential operator associated with a vector
    field. The differential is the previous opaque exact
    graph; the representative is used only on its domain.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  NormDifferentialSealed NormClassOneUP NormRegularity
  PartialFunctionExtensionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section LieScalarDifferential.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation abs:=(fun t:R^o=>`|t|).
Variable U:set X.

(** Source for [lie_scalar_differential]: the actual
    Dg in the original scalar operator, Federer 4.1.34,
    p. 394. This abbreviates the already sealed partial
    differential and its graph-preserving extension. *)
Definition lie_scalar_differential (g:X->R^o):X->Hom X R^o:=
  @PartialFunctionExtension.value X (Hom X R^o)
    (@NormDifferential.value R X R^o NX abs hNX (@scalar_absolute_value_norm R) U g) 0.

(** Source for [lie_scalar_differential_unique]: every
    original actual differential has this value, supporting
    Federer 4.1.34, p. 394. *)
Lemma lie_scalar_differential_unique (g:X->R^o) x (A:Hom X R^o):
  has_norm_differential NX abs U g x A->lie_scalar_differential g x=A.
Proof.
move=>hA;apply:(@PartialFunctionExtension.laws X (Hom X R^o)
  (@NormDifferential.value R X R^o NX abs hNX (@scalar_absolute_value_norm R) U g) 0 x A).
exact:(@NormDifferential.laws R X R^o NX abs hNX (@scalar_absolute_value_norm R) U g x A).2 hA.
Qed.

(** Source for [lie_scalar_differential_actual]: a class-one
    g supplies the actual derivative at every x in U,
    supporting the C2 scalar commutator of 4.1.34, p. 394. *)
Theorem lie_scalar_differential_actual (g:X->R^o):
  norm_class hNX (@scalar_absolute_value_norm R) U g 1%N->
  forall x,U x->has_norm_differential NX abs U g x (lie_scalar_differential g x).
Proof.
move=>hg x hx.
have[A hA]:=(@norm_class_firstP R X R^o NX abs hNX (@scalar_absolute_value_norm R) U g).1 hg.
have hActual:=norm_class_one_differential hA hx.
rewrite (lie_scalar_differential_unique hActual);exact:hActual.
Qed.

(** Source for [lie_scalar_operator]: alpha maps g to
    <alpha,Dg>, Federer 4.1.34, p. 394. The original
    domain and scalar function are unchanged. *)
Definition lie_scalar_operator (alpha:X->X) (g:X->R^o) (x:X):R^o:=
  lie_scalar_differential g x (alpha x).
End LieScalarDifferential.
