(** Federer (1969), 4.1.32, p. 393: the
    distinguished original increasing-cube simplex is genuine.
    Successive coordinate-difference covectors separate its
    edges by the Kronecker pairing. Apply the previously
    proved finite independence criterion of 1.4.3, p. 19;
    no determinant or volume normalization is assumed.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom FiniteCoordinates GrassmannAbbreviations
  EuclideanInnerProduct EuclideanScalarCoordinateMaps FiniteIndependence
  CurrentSimplexFrame IncreasingCubeVertices.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [cube_path_indicator_difference]: successive
    original path coordinates separate exactly one edge,
    supporting nondegeneracy in 4.1.32, p. 393,
    through the Kronecker criterion of 1.4.3, p. 19. *)
Local Lemma cube_path_indicator_difference (R:realType) i k:
  (if (i<=k)%N then 1 else 0:R)-(if (i<k)%N then 1 else 0)=
    (if i==k then 1 else 0).
Proof.
case:(eqVneq i k)=>[->|hik].
- by rewrite leqnn ltnn subr0.
- rewrite leq_eqVlt (negbTE hik) /=.
  by case:(i<k)%N;rewrite subrr.
Qed.

(** Source for [increasing_cube_simplex_nondegenerate]: the
    original ordered simplex [0,e_1,e_1+e_2,...,sum e_i]
    has independent edges in every dimension, supporting
    arbitrary affine parametrisation in 4.1.32, p. 393.
    The empty edge family in degree zero is retained. *)
Theorem increasing_cube_simplex_nondegenerate (R:realType) m
    (v:'I_(m.+1)->R_n R m):is_increasing_cube_vertices v->
    is_nondegenerate_current_simplex v.
Proof.
move=>hV.
have hZero:=@increasing_cube_vertices_zero R m v hV.
have hSeparators i:exists f:{linear R_n R m->R^o},
    forall k,f (@current_simplex_edge_family R m m v k)=
      (if i==k then 1 else 0).
  case:(ltnP i.+1 m)=>hNext.
  - pose j:'I_m:=Ordinal hNext.
    exists (hom_as_linear ((@euclidean_scalar_coordinate_map R m i)-
      (@euclidean_scalar_coordinate_map R m j)))=>k.
    rewrite /current_simplex_edge_family hZero subr0.
    change (v (lift ord0 k) i-v (lift ord0 k) j=(if i==k then 1 else 0)).
    rewrite !hV.
    have hFirst:(i<lift ord0 k)%N=(i<=k)%N.
      change ((i<k.+1)%N=(i<=k)%N);exact:ltnS.
    have hSecond:(j<lift ord0 k)%N=(i<k)%N.
      change ((i.+1<k.+1)%N=(i<k)%N);exact:ltnS.
    by rewrite hFirst hSecond cube_path_indicator_difference -val_eqE.
  - exists (hom_as_linear (@euclidean_scalar_coordinate_map R m i))=>k.
    rewrite /current_simplex_edge_family hZero subr0.
    change (v (lift ord0 k) i=(if i==k then 1 else 0)).
    rewrite hV.
    have hFirst:(i<lift ord0 k)%N=(i<=k)%N.
      change ((i<k.+1)%N=(i<=k)%N);exact:ltnS.
    have hBound:(k<=i)%N.
      have h:=leq_trans (ltn_ord k) hNext.
      by rewrite ltnS in h.
    have hEquality:(i<=k)%N=((i:nat)==(k:nat)).
      by rewrite eqn_leq hBound andbT.
    by rewrite hFirst hEquality -val_eqE.
have[f hF]:=choice hSeparators.
exact:(@finite_independent_separating R [the finType of 'I_m] (R_n R m)
  (@current_simplex_edge_family R m m v) f hF).
Qed.
