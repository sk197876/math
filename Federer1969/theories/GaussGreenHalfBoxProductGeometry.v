(** Federer (1969), 4.1.31, p. 391:
    identify W and W+ with
    the original ordered Cartesian factors
    used by 4.1.8, p. 362.
    The first scalar coordinate remains
    first; the remaining j coordinates
    retain their printed orientation order. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanCartesianMap EuclideanOneCoordinate
  GaussGreenHalfBoxUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [gauss_green_unit_cube_join]: the original
    cube W has the literal
    ordered coordinate product used in
    4.1.31, p. 391.
    Empty coordinate blocks retain their
    original one-point spaces. *)
Lemma gauss_green_unit_cube_join (R : realType) a b
    (u : R_n R a) (v : R_n R b) :
  gauss_green_unit_cube (euclidean_block_join (u,v)) <->
  gauss_green_unit_cube u /\ gauss_green_unit_cube v.
Proof.
split.
- move=> h; split=> i; first have := h (lshift b i); last have := h (rshift a i);
    by rewrite ?euclidean_block_join_left ?euclidean_block_join_right.
- move=>[hu hv] i;case:(split_ordP i)=>[k ->|k ->].
  + by rewrite euclidean_block_join_left; exact: hu k.
  + by rewrite euclidean_block_join_right; exact: hv k.
Qed.

(** Source for [gauss_green_unit_cube_product]: the actual
    open containing domain is the
    first scalar interval times the
    transverse cube, 4.1.31, p. 391. *)
Lemma gauss_green_unit_cube_product (R : realType) j :
  @euclidean_cartesian_set R 1%N j
    (@gauss_green_unit_cube R 1%N) (@gauss_green_unit_cube R j)=
    @gauss_green_unit_cube R j.+1.
Proof.
apply/seteqP; split=> x hx.
- have h := (gauss_green_unit_cube_join (euclidean_block_split x).1
      (euclidean_block_split x).2).2 hx.
  by rewrite euclidean_block_splitK in h.
- apply: (gauss_green_unit_cube_join (euclidean_block_split x).1
    (euclidean_block_split x).2).1.
  by rewrite euclidean_block_splitK.
Qed.

(** Source for [gauss_green_first_block_coordinate]: the first
    coordinate in the product proof
    is exactly x_1 in the
    original half-box inequality, 4.1.31,
    p. 391. *)
Lemma gauss_green_first_block_coordinate (R : realType) j (x : R_n R j.+1) :
  (@euclidean_block_split R 1%N j x).1 ord0=x ord0.
Proof.
rewrite /euclidean_block_split /= ffunE.
congr (x _); exact: val_inj.
Qed.

(** Source for [gauss_green_positive_half_box_product]: W+ is
    the actual (0,1) first factor
    times the transverse cube. This
    equality concerns the original carrier,
    not an enlarged support box,
    4.1.31, p. 391. *)
Lemma gauss_green_positive_half_box_product (R : realType) j :
  @gauss_green_positive_half_box R j=
    @euclidean_cartesian_set R 1%N j
      [set z : R_n R 1%N | 0<z ord0<1] (@gauss_green_unit_cube R j).
Proof.
apply/seteqP; split=> x hx.
- have hBlocks : @euclidean_cartesian_set R 1%N j
      (@gauss_green_unit_cube R 1%N) (@gauss_green_unit_cube R j) x.
    rewrite (@gauss_green_unit_cube_product R j);exact:hx.1.
  split;last exact:hBlocks.2.
  change (0<(@euclidean_block_split R 1%N j x).1 ord0<1).
  rewrite (@gauss_green_first_block_coordinate R j x);apply/andP;split;first exact:hx.2.
  have h:=hx.1 ord0;rewrite ltr_norml in h;exact:(andP h).2.
- have hBounds:0<x ord0<1.
    rewrite -(@gauss_green_first_block_coordinate R j x);exact:hx.1.
  have [hLow hHigh]:=andP hBounds.
  have hBlocks : @euclidean_cartesian_set R 1%N j
      (@gauss_green_unit_cube R 1%N) (@gauss_green_unit_cube R j) x.
    split;last exact:hx.2.
    move=>i;rewrite (ord1 i) (@gauss_green_first_block_coordinate R j x) ltr_norml.
    apply/andP;split;last exact:hHigh.
    have hMinus:(-1:R)<0 by lra.
    exact:lt_trans hMinus hLow.
  split;last exact:hLow.
  rewrite -(@gauss_green_unit_cube_product R j);exact:hBlocks.
Qed.

(** Source for [gauss_green_half_product_on_cube]: in W,
    the first positive interval alone
    cuts out W+. This local
    equality allows the unchanged transverse
    Euclidean current as the second
    factor in 4.1.31, p. 391. *)
Lemma gauss_green_half_product_on_cube (R : realType) j (x : R_n R j.+1) :
  gauss_green_unit_cube x ->
  @euclidean_cartesian_set R 1%N j
    [set z : R_n R 1%N | 0<z ord0<1] setT x <->
    gauss_green_positive_half_box x.
Proof.
move=>hW;split.
- move=>[hFirst _];split;first exact:hW.
  have hBounds:0<x ord0<1.
    rewrite -(@gauss_green_first_block_coordinate R j x);exact:hFirst.
  exact:(andP hBounds).1.
- move=>[hCube hPositive];split;last exact Logic.I.
  change (0<(@euclidean_block_split R 1%N j x).1 ord0<1).
  rewrite (@gauss_green_first_block_coordinate R j x);apply/andP;split;first exact:hPositive.
  have h:=hCube ord0;rewrite ltr_norml in h;exact:(andP h).2.
Qed.
