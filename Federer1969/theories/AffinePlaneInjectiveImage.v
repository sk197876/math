(** Federer (1969), 4.1.32, p. 393: an
    injective affine coordinate change sends a lower
    affine plane to a plane of the
    same dimension. Reuse the finite-dimensional
    injective subspace-image law of 1.6.2,
    p. 24.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom ModuleQuotient AffineMaps AffineSubspaceSpace GrassmannAbbreviations
  GrassmannSubspaces GrassmannInjectiveImage FiniteCoordinates EuclideanInnerProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [affine_plane_injective_image]:
    retain the original (m-1)-plane support-intersection
    conclusion after an injective affine coordinate
    image in 4.1.32, p. 393. Arbitrary
    affine-plane dimensions and dimension zero are
    allowed; no ambient invertibility is assumed. *)
Theorem affine_plane_injective_image (R:realType) n nu d
    (f:R_n R n->R_n R nu):
  is_affine_map f->injective f->forall A,
  @is_affine_subspace_dim R (R_n R n) d A->
  @is_affine_subspace_dim R (R_n R nu) d (f @` A).
Proof.
move=>hF hInjective A [a [W ->]].
pose L:=@HomMap R (R_n R n) (R_n R nu) (affine_linear_part f)
  (introT (asboolP _) (@affine_linear_part_linear R (R_n R n) (R_n R nu) f hF)).
have hLInjective:injective L.
  move=>x y hxy;apply:hInjective.
  have hEqual:=congr1 (fun z=>z+f 0) hxy.
  change ((f x-f 0)+f 0=(f y-f 0)+f 0) in hEqual.
  by rewrite !subrK in hEqual.
have[Z hZ]:=@grassmann_injective_image R (R_n R n) (R_n R nu) d W L
  nu (@coordinate_basis R nu) (@coordinate_basisP R nu) hLInjective.
have hTranslate x:f (a+x)=f a+L x.
  rewrite (affine_decomposition f (a+x)).
  change (f 0+L (a+x)=f a+L x).
  by rewrite linearD addrA -(affine_decomposition f a).
exists (f a),Z;apply/seteqP;split=>y.
- move=>[x hx <-].
  change (grassmann_val Z (f x-f a)).
  rewrite hZ;exists (x-a);first exact:hx.
  have hFormula:=hTranslate (x-a).
  rewrite addrC subrK in hFormula.
  by rewrite hFormula [f a + L (x-a)]addrC addrK.
- move=>hy;change (grassmann_val Z (y-f a)) in hy.
  rewrite hZ in hy;have[x hx hxy]:=hy.
  exists (a+x);first exact:affine_coset_add hx.
  by rewrite hTranslate hxy addrC subrK.
Qed.
