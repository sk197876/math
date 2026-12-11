(** Federer (1969), 4.1.32, p. 393: isolate
    one genuine simplex in the already proved cube
    decomposition of 4.1.11, p. 366. The original
    ordered prism vertices preserve a leading coordinate;
    a positive insertion has an inverted coordinate order.
    These geometric laws use only the public prism
    ranges, not the chosen vertex construction.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanBlockCoordinates CurrentCartesianPointInclusion
  CurrentPrismVerticesUP CurrentPrismVerticesSealed CurrentPrismVertexProperty.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [is_leading_unit_cube_path]: ordered cube
    paths in the original prism refinement have coordinates
    in [0,1], start at zero, and have a first
    coordinate step which remains one thereafter, supporting
    4.1.32, p. 393, through 4.1.11, p. 366.
    This is an independent geometric predicate on supplied
    vertices. It is used only in positive dimension. *)
Definition is_leading_unit_cube_path (R:realType) m
    (v:'I_(m.+1)->R_n R m):Prop:=
  (forall r i,0<=v r i<=1) /\v ord0=0 /\
  exists i:'I_m,forall r:'I_(m.+1),r!=ord0->v r i= 1.

Section CubePathPrismGeometry.
Variable R:realType.
Variable m:nat.
Variable v:'I_(m.+1)->R_n R m.
Local Notation Lower:=(@current_cartesian_point_inclusion R 1%N m
  (@euclidean_one_embed R 0)).
Local Notation Upper:=(@current_cartesian_point_inclusion R 1%N m
  (@euclidean_one_embed R 1)).
Local Notation P:=(fun k=>@CurrentPrismVertices.value (R_n R m) (R_n R m.+1)
  Lower Upper m v k).

(** Source for [cube_prism_inclusion_first]: the added
    first coordinate is the original lower or upper
    endpoint, supporting the cube/prism refinement of
    4.1.32, p. 393, from 4.1.11, p. 366. *)
Local Lemma cube_prism_inclusion_first a (x:R_n R m):
  @current_cartesian_point_inclusion R 1%N m (@euclidean_one_embed R a) x
    (lshift m (ord0:'I_1))=a.
Proof.
by rewrite /current_cartesian_point_inclusion euclidean_block_join_left
  /euclidean_one_embed ffunE.
Qed.

(** Source for [cube_prism_inclusion_tail]: the original
    lower-dimensional coordinates are unchanged by either
    endpoint inclusion, supporting 4.1.32, p. 393. *)
Local Lemma cube_prism_inclusion_tail a (x:R_n R m) i:
  @current_cartesian_point_inclusion R 1%N m (@euclidean_one_embed R a) x
    (rshift 1%N i)=x i.
Proof. by rewrite /current_cartesian_point_inclusion euclidean_block_join_right. Qed.

(** Source for [cube_prism_coordinate_range]: the original
    ordered prism retains every unit-cube coordinate bound,
    supporting the distinguished-cell argument in 4.1.32,
    p. 393, by the old public prism ranges. *)
Lemma cube_prism_coordinate_range:
  (forall r i,0<=v r i<=1)->forall k r i,0<=P k r i<=1.
Proof.
move=>hRange k.
apply:(@current_prism_vertex_property (R_n R m) (R_n R m.+1)
  Lower Upper m v k (fun z=>forall i,0<=z i<=1)).
- move=>r i;case:(@split_ordP 1%N m i)=>s ->.
  + rewrite (ord1 s) cube_prism_inclusion_first;by rewrite lexx ler01.
  + rewrite cube_prism_inclusion_tail;exact:hRange.
- move=>r i;case:(@split_ordP 1%N m i)=>s ->.
  + rewrite (ord1 s) cube_prism_inclusion_first;by rewrite ler01 lexx.
  + rewrite cube_prism_inclusion_tail;exact:hRange.
Qed.

(** Source for [cube_prism_first_vertex_zero]: the original
    first vertex stays zero in the unit-cube prism,
    supporting 4.1.32, p. 393. *)
Lemma cube_prism_first_vertex_zero:v ord0=0->forall k,P k ord0=0.
Proof.
move=>hZero k.
rewrite -current_prism_widen_zero
  ((@CurrentPrismVertices.laws (R_n R m) (R_n R m.+1) Lower Upper).1
    m v k ord0 (leq0n k)) hZero.
apply/ffunP=>i;case:(@split_ordP 1%N m i)=>s ->.
- by rewrite (ord1 s) cube_prism_inclusion_first ffunE.
- by rewrite cube_prism_inclusion_tail !ffunE.
Qed.

(** Source for [cube_prism_leading_coordinate]: each original
    positive-dimensional cube path retains a leading coordinate
    after the ordered prism step, supporting 4.1.32,
    p. 393. The inserted coordinate leads when k=0;
    otherwise the old leading coordinate remains first. *)
Theorem cube_prism_leading_coordinate:
  is_leading_unit_cube_path v->forall k,is_leading_unit_cube_path (P k).
Proof.
move=>[hRange [hZero [i hLeading]]] k.
split;first exact:cube_prism_coordinate_range hRange k.
split;first exact:cube_prism_first_vertex_zero hZero k.
case:(eqVneq k ord0)=>[->|hk].
- exists (lshift m (ord0:'I_1))=>r hr.
  case:(unliftP ord0 r)=>[s hR|hR]; last by move: hr; rewrite hR eqxx.
  rewrite hR.
  rewrite ((@CurrentPrismVertices.laws (R_n R m) (R_n R m.+1)
    Lower Upper).2 m v ord0 s (leq0n s)).
  exact:cube_prism_inclusion_first.
- exists (rshift 1%N i)=>r hr.
  case:(unliftP ord0 r)=>[s hR|hR]; last by move: hr; rewrite hR eqxx.
  rewrite hR.
  case:(leqP k s)=>hks.
  + rewrite ((@CurrentPrismVertices.laws (R_n R m) (R_n R m.+1)
      Lower Upper).2 m v k s hks) cube_prism_inclusion_tail.
    apply:hLeading;apply/eqP=>hS.
    have hK:(k<=0)%N by move: hks; rewrite hS.
    have hZeroK:k=ord0.
      apply:val_inj;apply/eqP;by rewrite eqn_leq hK leq0n.
    by rewrite hZeroK eqxx in hk.
  + have hBound:(s.+1<m.+1)%N:=leq_ltn_trans hks (ltn_ord k).
    pose t:'I_(m.+1):=Ordinal hBound.
    have hIndex:widen_ord (leqnSn m.+1) t=lift ord0 s.
      by apply:val_inj.
    rewrite -hIndex ((@CurrentPrismVertices.laws (R_n R m) (R_n R m.+1)
      Lower Upper).1 m v k t hks) cube_prism_inclusion_tail.
    apply:hLeading;apply/eqP=>hT.
    have hVal:=congr1 val hT;by rewrite /t /= in hVal.
Qed.

(** Source for [cube_prism_lifted_inversion]: an original
    reversed coordinate order survives every ordered prism,
    supporting elimination of all other cube simplexes in
    the final cell refinement of 4.1.32, p. 393. *)
Lemma cube_prism_lifted_inversion (i j:'I_m):
  (forall r,v r i<=v r j)->forall k r,
    P k r (rshift 1%N i)<=P k r (rshift 1%N j).
Proof.
move=>hOrder k.
apply:(@current_prism_vertex_property (R_n R m) (R_n R m.+1)
  Lower Upper m v k (fun z=>z (rshift 1%N i)<=z (rshift 1%N j))).
- move=>r;rewrite !cube_prism_inclusion_tail;exact:hOrder.
- move=>r;rewrite !cube_prism_inclusion_tail;exact:hOrder.
Qed.

(** Source for [cube_prism_positive_insertion_inversion]: when
    k>0, an old coordinate increases before the added
    first coordinate. Thus every original prism vertex
    satisfies x_0<=x_i for some i>0, supporting the
    distinguished cube-simplex restriction in 4.1.32, p. 393.
    This conclusion follows from the two original prism
    ranges, without a triangulation construction. *)
Theorem cube_prism_positive_insertion_inversion:
  is_leading_unit_cube_path v->forall k,k!=ord0->
    exists i:'I_m,forall r,P k r (lshift m (ord0:'I_1))<=P k r (rshift 1%N i).
Proof.
move=>[hRange [hZero [i hLeading]]] k hk.
exists i=>r.
case:(unliftP ord0 r)=>[s ->|->].
- case:(leqP k s)=>hks.
  + rewrite ((@CurrentPrismVertices.laws (R_n R m) (R_n R m.+1)
      Lower Upper).2 m v k s hks) cube_prism_inclusion_first
      cube_prism_inclusion_tail.
    have hS:s!=ord0.
      apply/eqP=>hS.
      have hK:(k<=0)%N by move: hks; rewrite hS.
      have hZeroK:k=ord0.
        apply:val_inj;apply/eqP;by rewrite eqn_leq hK leq0n.
      by rewrite hZeroK eqxx in hk.
    by rewrite (@hLeading s hS) lexx.
  + have hBound:(s.+1<m.+1)%N:=leq_ltn_trans hks (ltn_ord k).
    pose t:'I_(m.+1):=Ordinal hBound.
    have hIndex:widen_ord (leqnSn m.+1) t=lift ord0 s.
      by apply:val_inj.
    rewrite -hIndex ((@CurrentPrismVertices.laws (R_n R m) (R_n R m.+1)
      Lower Upper).1 m v k t hks) cube_prism_inclusion_first
      cube_prism_inclusion_tail.
    have hBounds:=andP (hRange t i);exact:hBounds.1.
- rewrite -current_prism_widen_zero
    ((@CurrentPrismVertices.laws (R_n R m) (R_n R m.+1)
      Lower Upper).1 m v k ord0 (leq0n k))
    cube_prism_inclusion_first cube_prism_inclusion_tail hZero.
  by rewrite ffunE lexx.
Qed.
End CubePathPrismGeometry.
