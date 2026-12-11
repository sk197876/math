(** Federer (1969), 4.1.32, p. 393: identify
    each containing m-plane with Euclidean coordinate
    space without changing mass. The orthogonal
    frame and its adjoint from 1.7.2 and
    1.7.7, pp. 28 and 34, give an
    isometric affine section and a nonexpanding affine
    retraction. These are existence witnesses, not a
    new chosen parametrisation.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom InnerProductUP InnerProductLaws InnerNorm
  GrassmannAbbreviations GrassmannSubspaces FiniteCoordinates EuclideanInnerProduct
  GrassmannHomogeneousSpace AffineMaps AffineSubspaceSpace AdjointUP Adjoint
  AdjointLaws OrthogonalMaps ProjectionNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [affine_plane_nonexpanding_section_exists]:
    the affine coordinate change underlying the final
    common-plane decomposition of 4.1.32, p. 393,
    preserves all distances in the plane, while
    its ambient left inverse does not increase
    distances. Both conclusions retain dimension zero;
    neither chooses a point in a compact
    set that may be empty. *)
Theorem affine_plane_nonexpanding_section_exists (R:realType) n d
    (A:set (R_n R n))
    (hA:@is_affine_subspace_dim R (R_n R n) d A):
  exists (f:R_n R d->R_n R n) (g:R_n R n->R_n R d),
    is_affine_map f /\is_affine_map g /\
    (forall x,g (f x)=x) /\
    (forall y,(exists x,f x=y)<->A y) /\
    (forall x y,inner_norm (@euclidean_inner_productP R n) (f x-f y)=
      inner_norm (@euclidean_inner_productP R d) (x-y)) /\
    forall x y,inner_norm (@euclidean_inner_productP R d) (g x-g y)<=
      inner_norm (@euclidean_inner_productP R n) (x-y).
Proof.
have[a [W ->]]:=hA.
have[j [hOrthogonal hRange]]:=@grassmann_orthogonal_frame R
  (R_n R d) (R_n R n) (@euclidean_inner_product R d)
  (@euclidean_inner_product R n) (@euclidean_inner_productP R d)
  (@euclidean_inner_productP R n) d (@coordinate_basis R d)
  (@coordinate_basisP R d) W.
pose p:=@inner_adjoint R (R_n R d) (R_n R n)
  (@euclidean_inner_product R d) (@euclidean_inner_product R n)
  (@euclidean_inner_productP R d) (@euclidean_inner_productP R n)
  d (@coordinate_basis R d) (@coordinate_basisP R d) j.
have hAdjoint:is_adjoint (@euclidean_inner_product R d)
    (@euclidean_inner_product R n) j p:=
  @inner_adjointP R (R_n R d) (R_n R n)
    (@euclidean_inner_product R d) (@euclidean_inner_product R n)
    (@euclidean_inner_productP R d) (@euclidean_inner_productP R n)
    d (@coordinate_basis R d) (@coordinate_basisP R d) j.
have hProjection:is_orthogonal_projection (@euclidean_inner_product R n)
    (@euclidean_inner_product R d) p.
  by exists j;split.
have hCancel:forall x,p (j x)=x.
  move=>x;apply:(inner_vectors_ext (@euclidean_inner_productP R d))=>z.
  by rewrite hAdjoint hOrthogonal.
pose f:=fun x:R_n R d=>a+j x.
pose g:=fun y:R_n R n=>-p a+p y.
have[hFAffine _ _ _]:=@affine_isomorphism R (R_n R d) (R_n R n) j a.
have[hGAffine _ _ _]:=@affine_isomorphism R (R_n R n) (R_n R d) p (-p a).
exists f,g;split;first exact:hFAffine.
split;first exact:hGAffine.
split.
- move=>x;by rewrite /g /f linearD addrA addNr add0r hCancel.
split.
- move=>y;split.
  + move=>[x <-];apply:affine_coset_add.
    apply:(hRange (j x)).2;by exists x.
  + move=>hy;have[x hx]:=(hRange (y-a)).1 hy.
    exists x;by rewrite /f hx addrC subrK.
split.
- move=>x y;rewrite /f opprD addrACA subrr add0r -linearB.
  exact:(@orthogonal_map_norm R (R_n R d) (R_n R n)
    (@euclidean_inner_product R d) (@euclidean_inner_product R n)
    (@euclidean_inner_productP R d) (@euclidean_inner_productP R n)
    j hOrthogonal (x-y)).
- move=>x y;rewrite /g opprD addrACA subrr add0r -linearB.
  exact:(@orthogonal_projection_norm_bound R (R_n R n) (R_n R d)
    (@euclidean_inner_product R n) (@euclidean_inner_product R d)
    (@euclidean_inner_productP R n) (@euclidean_inner_productP R d)
    p hProjection (x-y)).
Qed.

Arguments affine_plane_nonexpanding_section_exists : clear implicits.
