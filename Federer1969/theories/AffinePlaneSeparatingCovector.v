(** Federer (1969), 4.1.32, p. 393: a
    point outside a containing affine plane is
    separated from that plane by an affine
    equation. The orthogonal projection of
    1.7.4, p. 30, supplies the normal
    residual and its positive square.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom ModuleQuotient AffineSubspaceSpace GrassmannAbbreviations
  GrassmannSubspaces FiniteCoordinates EuclideanInnerProduct GrassmannHomogeneousSpace
  InnerProductUP InnerProductLaws Bilinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [affine_plane_separating_covector]:
    choose an affine cutting equation containing
    one original m-plane and excluding a
    specified point outside it, supporting the
    lower-plane intersections in 4.1.32, p. 393.
    The covector and constant are existence
    witnesses; no separation premise is assumed. *)
Theorem affine_plane_separating_covector (R:realType) n m
    (A:set (R_n R n))
    (hA:@is_affine_subspace_dim R (R_n R n) m A) b:
  ~A b->exists (l:Hom (R_n R n) R^o) c,
    (forall x,A x->l x=c) /\l b!=c.
Proof.
move=>hOutside;have[a [W hSet]]:=hA;rewrite hSet in hOutside *.
pose X:=R_n R n.
pose B:=@euclidean_inner_product R n.
pose hB:=@euclidean_inner_productP R n.
pose P:=@grassmann_projection R (R_n R m) X (@euclidean_inner_product R m)
  B (@euclidean_inner_productP R m) hB m (@coordinate_basis R m)
  (@coordinate_basisP R m) W.
pose hP:=@grassmann_projectionP R (R_n R m) X (@euclidean_inner_product R m)
  B (@euclidean_inner_productP R m) hB m (@coordinate_basis R m)
  (@coordinate_basisP R m) W.
pose w:=b-a.
pose v:=w-P w.
have hV:v!=0.
  apply/eqP=>hZero;apply:hOutside.
  have hEqual:w= P w by apply/eqP;rewrite -subr_eq0;apply/eqP; exact hZero.
  change (grassmann_val W w).
  rewrite hEqual;exact:hP.1 w.
have hSquare:B v v!=0 by rewrite (inner_self_eq0 hB).
have hLinear:linear (fun x:X=>(B v x:R^o)):=(inner_bilinear hB).2 v.
pose l:=@HomMap R X R^o (fun x=>B v x) (introT (asboolP _) hLinear).
have hZeroOnW x:grassmann_val W x->l x=0.
  move=>hx;exact:hP.2 w x hx.
have hAtResidual:l w=B v v.
  have hDecompose:w=v+P w by rewrite /v subrK.
  have hSplit:l w=l v+l (P w):=
    eq_trans (congr1 l hDecompose) (linearD l v (P w)).
  have hProjected:l (P w)=0:=hZeroOnW (P w) (hP.1 w).
  by rewrite hSplit hProjected addr0.
exists l,(l a);split.
- move=>x hx;have hZero:l (x-a)=0:=hZeroOnW _ hx.
  have hDifference:l x-l a=0:=eq_trans (esym (linearB l x a)) hZero.
  apply/eqP;rewrite -subr_eq0;apply/eqP;exact:hDifference.
- apply/eqP=>hEqual.
  have hZero:l w=0.
    transitivity (l b-l a);first exact:(linearB l b a).
    by rewrite hEqual subrr.
  have hSquareZero:B v v=0:=eq_trans (esym hAtResidual) hZero.
  by rewrite hSquareZero eqxx in hSquare.
Qed.
