(** Federer (1969), 4.1.32, p. 393: two
    distinct m-dimensional containing affine planes meet
    within an (m-1)-plane. An original separating
    covector pulls back to Euclidean coordinates
    on the second plane. A zero
    pullback gives an empty intersection; it
    does not require a point there.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom AffineMaps AffineSubspaceSpace GrassmannAbbreviations
  GrassmannSubspaces FiniteCoordinates EuclideanInnerProduct
  AffinePlaneLipschitzSection AffinePlaneDimensionInclusion
  AffinePlaneSeparatingCovector AffinePlaneInjectiveImage NonzeroCovectorAffinePlane.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [affine_plane_intersection_subplane]:
    the original geometric lower-plane intersection
    assertion needed when the final decomposition
    of 4.1.32, p. 393, contains
    cells in distinct containing planes. Positive
    m is retained; parallel disjoint planes
    are handled without a chosen intersection point. *)
Theorem affine_plane_intersection_subplane (R:realType) n j
    (A B:set (R_n R n)):
  @is_affine_subspace_dim R (R_n R n) j.+1 A->
  @is_affine_subspace_dim R (R_n R n) j.+1 B->A<>B->
  exists P:set (R_n R n),@is_affine_subspace_dim R (R_n R n) j P /\
    (A `&` B) `<=` P.
Proof.
move=>hA hB hDifferent.
have[b [hb hOutside]]:exists b,B b /\~A b.
  case:(pselect (exists b,B b /\~A b))=>[hThere|hNone];first exact:hThere.
  exfalso;apply:hDifferent;symmetry.
  apply:(@affine_plane_equal_dimension_inclusion R (R_n R n) j.+1 B A hB hA).
  move=>x hx;apply:contrapT=>hNotA;apply:hNone;by exists x.
have[l [c [hOnA hAtB]]]:=@affine_plane_separating_covector R n j.+1 A hA b hOutside.
have[f [g [hF [hG [hCancel hRange]]]]]:=
  @affine_plane_lipschitz_section_exists R n j.+1 B hB.
pose X:=R_n R j.+1.
pose L:=@HomMap R X (R_n R n) (affine_linear_part f)
  (introT (asboolP _) (@affine_linear_part_linear R X (R_n R n) f hF)).
pose a:=hom_comp l L.
have hFormula x:l (f x)=l (f 0)+a x.
  rewrite (affine_decomposition f x) linearD;reflexivity.
have hInjective:injective f:=can_inj hCancel.
case hZero:(a==0).
- have hAZero:a=0:=eqP hZero.
  have hConstant:forall x,l (f x)=l (f 0).
    by move=>x;rewrite hFormula hAZero hom_zeroE addr0.
  have[xb hxb]:=(hRange b).2 hb.
  have hAway:l (f 0)!=c by rewrite -(hConstant xb) hxb.
  have hCoordinate:linear (fun x:X=>(x ord0:R^o)).
    move=>r x y;by rewrite !ffunE.
  pose e:=@HomMap R X R^o (fun x=>x ord0) (introT (asboolP _) hCoordinate).
  have he:e!=0.
    apply/eqP=>he;have h:=congr1 (fun q:Hom X R^o=>q (@coordinate_basis R j.+1 ord0)) he.
    change ((@coordinate_basis R j.+1 ord0) ord0=0) in h.
    rewrite /coordinate_basis ffunE eqxx in h.
    exact:(elimN eqP (oner_neq0 R) h).
  pose Q:=[set x:X|e x=0].
  have hQ:@is_affine_subspace_dim R X j Q:=
    @nonzero_covector_successor_affine_plane R j e 0 he.
  exists (f @` Q);split.
  + exact:(@affine_plane_injective_image R j.+1 n j f hF hInjective Q hQ).
  + move=>y [hyA hyB];exfalso.
    have[x hx]:=(hRange y).2 hyB.
    have hAt:l (f 0)=c by rewrite -(hConstant x) hx;exact:hOnA y hyA.
    by rewrite hAt eqxx in hAway.
- have hNonzero:a!=0 by rewrite hZero.
  pose Q:=[set x:X|a x=c-l (f 0)].
  have hQ:@is_affine_subspace_dim R X j Q:=
    @nonzero_covector_successor_affine_plane R j a (c-l (f 0)) hNonzero.
  exists (f @` Q);split.
  + exact:(@affine_plane_injective_image R j.+1 n j f hF hInjective Q hQ).
  + move=>y [hyA hyB];have[x hx]:=(hRange y).2 hyB.
    exists x;last exact:hx.
    have hAt:l (f 0)+a x=c by rewrite -hFormula hx;exact:hOnA y hyA.
    rewrite /Q;apply:(addrI (l (f 0))).
    by rewrite [RHS]addrC subrK.
Qed.
