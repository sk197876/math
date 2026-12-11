(** Federer (1969), 4.1.32, p. 393: distinguish
    the increasing coordinate-path simplex in the old
    rectangular prism decomposition of 4.1.11, p. 366.
    Specify its ordered vertex coordinates independently;
    the displayed coordinate witness proves existence only.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanBlockCoordinates CurrentCartesianPointInclusion
  CurrentPrismVerticesUP CurrentPrismVerticesSealed CubePathPrismGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [is_increasing_cube_vertices]: the ordered
    vertices 0,e_1,e_1+e_2,...,e_1+...+e_m singled out
    by the original repeated prism formula, supporting
    4.1.32, p. 393, from 4.1.11, p. 366.
    Dimension zero has its one original zero vertex. *)
Definition is_increasing_cube_vertices (R:realType) m
    (v:'I_(m.+1)->R_n R m):Prop:=
  forall r i,v r i=if (i<r)%N then 1 else 0.

(** Source for [increasing_cube_vertices_exists]: the original
    distinguished ordered cube vertices exist in every
    dimension, supporting 4.1.32, p. 393. The coordinate
    construction serves only as an existence witness. *)
Theorem increasing_cube_vertices_exists (R:realType) m:
  exists v:'I_(m.+1)->R_n R m,is_increasing_cube_vertices v.
Proof.
exists (fun r:'I_(m.+1)=>[ffun i:'I_m=>if (i<r)%N then (1:R) else 0]).
by move=>r i;rewrite ffunE.
Qed.

(** Source for [increasing_cube_vertices_unique]: the original
    ordered coordinate laws determine the distinguished
    family, supporting the prism induction of 4.1.32,
    p. 393, without exposing a chosen implementation. *)
Lemma increasing_cube_vertices_unique (R:realType) m
    (v w:'I_(m.+1)->R_n R m):
  is_increasing_cube_vertices v->is_increasing_cube_vertices w->v=w.
Proof.
move=>hV hW;apply:funext=>r;apply/ffunP=>i;by rewrite hV hW.
Qed.

(** Source for [increasing_cube_vertices_zero]: the original
    first increasing-cube vertex is zero, supporting the
    affine parametrisation used in 4.1.32, p. 393. *)
Lemma increasing_cube_vertices_zero (R:realType) m
    (v:'I_(m.+1)->R_n R m):is_increasing_cube_vertices v->v ord0=0.
Proof.
move=>hV;apply/ffunP=>i;by rewrite hV ltn0 ffunE.
Qed.

(** Source for [increasing_cube_vertices_leading]: in positive
    dimension the first coordinate leads the original
    increasing cube path, supporting its prism refinement
    in 4.1.32, p. 393. The leading-coordinate witness
    is not asserted in dimension zero. *)
Lemma increasing_cube_vertices_leading (R:realType) m
    (v:'I_(m.+1)->R_n R m):
  (0<m)%N->is_increasing_cube_vertices v->is_leading_unit_cube_path v.
Proof.
move=>hm hV;split.
- move=>r i;rewrite hV;case:ifP=>_;by rewrite ?lexx ?ler01.
- split;first exact:increasing_cube_vertices_zero hV.
  exists (Ordinal hm)=>r hr.
  have hPositive:(0<r)%N.
    rewrite lt0n;apply/eqP=>hZero.
    have hEqual:r=ord0 by apply:val_inj.
    by rewrite hEqual eqxx in hr.
  by rewrite hV /= hPositive.
Qed.

(** Source for [increasing_cube_vertices_prism_zero]: the
    k=0 original prism above the distinguished path is
    exactly the distinguished path in one higher dimension,
    with its original vertex order and positive sign,
    supporting the normalization in 4.1.32, p. 393. *)
Theorem increasing_cube_vertices_prism_zero (R:realType) m
    (v:'I_(m.+1)->R_n R m):is_increasing_cube_vertices v->
  is_increasing_cube_vertices
    (@CurrentPrismVertices.value (R_n R m) (R_n R m.+1)
      (@current_cartesian_point_inclusion R 1%N m (@euclidean_one_embed R 0))
      (@current_cartesian_point_inclusion R 1%N m (@euclidean_one_embed R 1))
      m v ord0).
Proof.
move=>hV.
pose Lower:=@current_cartesian_point_inclusion R 1%N m (@euclidean_one_embed R 0).
pose Upper:=@current_cartesian_point_inclusion R 1%N m (@euclidean_one_embed R 1).
pose P:=@CurrentPrismVertices.value (R_n R m) (R_n R m.+1) Lower Upper m v ord0.
move=>r i;case:(unliftP ord0 r)=>[s ->|->].
- rewrite ((@CurrentPrismVertices.laws (R_n R m) (R_n R m.+1)
    Lower Upper).2 m v ord0 s (leq0n s)).
  case:(@split_ordP 1%N m i)=>t ->.
  + rewrite (ord1 t).
    change (@euclidean_block_join R 1%N m (@euclidean_one_embed R 1,v s)
      (lshift m (ord0:'I_1)) = (if (0<s.+1)%N then 1 else 0)).
    by rewrite euclidean_block_join_left /euclidean_one_embed ffunE ltn0Sn.
  + change (@euclidean_block_join R 1%N m (@euclidean_one_embed R 1,v s)
      (rshift 1%N t) = (if (t.+1<s.+1)%N then 1 else 0)).
    by rewrite euclidean_block_join_right /= hV ltnS.
- rewrite (@cube_prism_first_vertex_zero R m v
    (@increasing_cube_vertices_zero R m v hV) ord0) ffunE ltn0.
  by [].
Qed.
