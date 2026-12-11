(** Giusti (2003), Lemma 3.3 and Theorem 3.7, pp. 90–92.
    The measure d x_i is Lebesgue measure on the coordinates other
    than i, with their inherited order. The induction splits off
    the first coordinate, which is the printed last-coordinate
    split after reindexing. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit
  EuclideanCoordinateTopology FiniteCoordinates InnerMetric.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevOmittedCoordinate.
Variable R : realType.
Local Notation E n := (inner_metric_space (@euclidean_inner_productP R n)).

Definition giusti_3_3_omit_coordinate n (i : 'I_n.+1) (x : E n.+1) : E n :=
  [ffun j : 'I_n => x (lift i j)].

Definition giusti_3_3_insert_coordinate n (i : 'I_n.+1) (z : E n) (t : R) : E n.+1 :=
  [ffun j : 'I_n.+1 => if unlift i j is Some l then z l else t].

Lemma giusti_3_3_omit_coordinate_continuous n (i : 'I_n.+1) :
  continuous (@giusti_3_3_omit_coordinate n i).
Proof.
apply: euclidean_map_continuous=> j.
have e : (fun x : E n.+1 => (@giusti_3_3_omit_coordinate n i x) j) =
  fun x : E n.+1 => x (lift i j).
  by apply: funext=> x; rewrite /giusti_3_3_omit_coordinate ffunE.
by rewrite e; exact: euclidean_coordinate_continuous.
Qed.

Lemma giusti_3_3_insert_coordinate_identity n (i : 'I_n.+1) (x : E n.+1) :
  giusti_3_3_insert_coordinate i (giusti_3_3_omit_coordinate i x) (x i) = x.
Proof.
apply/ffunP=> j.
case: (unliftP i j)=> [u ->|->]; rewrite /giusti_3_3_insert_coordinate ffunE.
- by rewrite liftK /giusti_3_3_omit_coordinate ffunE.
by rewrite unlift_none.
Qed.

Lemma giusti_3_7_insert_coordinate_line n (i : 'I_n.+1) (z : E n) (t : R) :
  (giusti_3_3_insert_coordinate i z 0+t*:(@coordinate_basis R n.+1 i) : E n.+1) =
    giusti_3_3_insert_coordinate i z t.
Proof.
apply/ffunP=> j.
case: (unliftP i j)=> [u ->|->]; rewrite /giusti_3_3_insert_coordinate /coordinate_basis !ffunE.
- rewrite liftK lift_eqF.
  change (z u+t*0=z u); by rewrite mulr0 addr0.
rewrite unlift_none eqxx.
change (0+t*1=t); by rewrite mulr1 add0r.
Qed.

Lemma giusti_3_3_omit_head_join n (x : E n) t :
  giusti_3_3_omit_coordinate ord0 (@euclidean_join R n (x,t)) = x.
Proof. by apply/ffunP=> j; rewrite /giusti_3_3_omit_coordinate ffunE euclidean_join_tail. Qed.

Local Lemma giusti_3_3_lift_omit_head n (i : 'I_n.+1) (j : 'I_n) :
  @lift n.+2 (@lift n.+2 ord0 i) (@lift n.+1 ord0 j) = @lift n.+2 ord0 (@lift n.+1 i j).
Proof.
apply: val_inj.
change (bump (i : nat).+1 (j : nat).+1 = (bump i j).+1).
exact: bumpS.
Qed.

Local Lemma giusti_3_3_omit_head_index n (i : 'I_n.+1) : @lift n.+2 (@lift n.+2 ord0 i) ord0 = ord0.
Proof. by apply: val_inj. Qed.

Lemma giusti_3_3_omit_tail_join n (i : 'I_n.+1) (x : E n.+1) t :
  giusti_3_3_omit_coordinate (lift ord0 i) (@euclidean_join R n.+1 (x,t)) =
    @euclidean_join R n (giusti_3_3_omit_coordinate i x,t).
Proof.
apply/ffunP=> j.
case: (unliftP ord0 j)=> [l ->|->].
- by rewrite /giusti_3_3_omit_coordinate ffunE giusti_3_3_lift_omit_head !euclidean_join_tail ffunE.
by rewrite /giusti_3_3_omit_coordinate ffunE giusti_3_3_omit_head_index !euclidean_join_head.
Qed.
End SobolevOmittedCoordinate.
