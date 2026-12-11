(** Federer (1969), 4.1.32, p. 393: the
    closed increasing chamber differs from its intersection
    with the original open unit rectangle only on
    coordinate hyperplanes. Their actual Lebesgue nullity
    was proved earlier in the book's cube arguments.
    The zero-dimensional box and chamber are both the
    original one-point space.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  OrientedRectangleDomain ScalarSegmentFactors ScalarRectangleBox
  ScalarRectangleBoxCoordinates EuclideanLebesgueDimensions EuclideanCoordinateHyperplaneNull
  IncreasingCubeChamber MeasureUP MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [unit_scalar_rectangle_ordered]: the original
    unit scalar factors are ordered, permitting the exact
    Euclidean current identity of 4.1.8, p. 362,
    in the simplex normalization of 4.1.32, p. 393. *)
Lemma unit_scalar_rectangle_ordered (R:realType) (f:seq (R*R)):
  all (fun a=>a==(0,1)) f->scalar_rectangle_ordered f.
Proof.
move=>hUnit;apply/allP=>a ha.
have /eqP hA:=(allP hUnit) a ha.
by rewrite hA /= ltr01.
Qed.

(** Source for [unit_scalar_rectangle_box_coordinates]: the
    actual old unit rectangle is exactly 0<x_i<1 in
    every original coordinate, supporting the closed chamber
    cut in 4.1.32, p. 393. Empty families remain. *)
Theorem unit_scalar_rectangle_box_coordinates (R:realType) (f:seq (R*R)):
  all (fun a=>a==(0,1)) f->
  forall x:R_n R (oriented_rectangle_dimension (@scalar_segment_factors R f)),
    @scalar_rectangle_box R f x<->forall i,0<x i<1.
Proof.
move=>hUnit x.
have hFactor (i:'I_(oriented_rectangle_dimension (@scalar_segment_factors R f))):
    nth (0,0) f (val i)=(0,1).
  have hIndex:(val i<size f)%N.
    rewrite -(@scalar_rectangle_dimension R f);exact:ltn_ord i.
  have hMember:(nth (0,0) f (val i))\in f:=mem_nth (0,0) hIndex.
  exact: (elimT eqP ((allP hUnit) _ hMember)).
rewrite scalar_rectangle_box_coordinates.
split=>hSides i.
- have h:=hSides i;by rewrite hFactor /= in h.
- by rewrite hFactor /=;exact:hSides i.
Qed.

(** Source for [unit_rectangle_chamber_almost_intersection]:
    the original closed chamber and its open-box intersection
    agree Lebesgue almost everywhere, supporting the actual
    Euclidean simplex cell in 4.1.32, p. 393. Every
    coordinate boundary is proved null using the old
    coordinate hyperplane theorem; none is assumed null. *)
Theorem unit_rectangle_chamber_almost_intersection (R:realType) (f:seq (R*R)):
  all (fun a=>a==(0,1)) f->
  measure_almost_everywhere
    (@euclidean_lebesgue_measure R
      (oriented_rectangle_dimension (@scalar_segment_factors R f)))
    [set x|(@scalar_rectangle_box R f `&`
      @increasing_cube_chamber R (oriented_rectangle_dimension (@scalar_segment_factors R f))) x<->
      @increasing_cube_chamber R (oriented_rectangle_dimension (@scalar_segment_factors R f)) x].
Proof.
move=>hUnit.
pose n:=oriented_rectangle_dimension (@scalar_segment_factors R f).
pose X:=R_n R n.
pose Leb:=@euclidean_lebesgue_measure R n.
pose hm:=euclidean_lebesgue_is_measure R n.
have hOff i b:measure_almost_everywhere Leb [set x:X|x i!=b].
  rewrite /measure_almost_everywhere.
  have hSet:~` [set x:X|x i!=b]=[set x:X|x i=b].
    apply/seteqP;split.
    * move=>x hNot;change (x i=b).
      case hEq:(x i==b);first exact (eqP hEq).
      exfalso;apply:hNot;change (is_true (x i!=b));by rewrite hEq.
    * move=>x hEqual hNe;change (x i=b) in hEqual.
      change (is_true (x i!=b)) in hNe;by rewrite hEqual eqxx in hNe.
  rewrite hSet;exact:euclidean_coordinate_hyperplane_null.
have hAll:=@measure_almost_everywhere_countable R X [the choiceType of 'I_n]
  Leb hm setT (fun i=>[set x:X|x i!=0 /\x i!=1]) (countableP _)
  (fun i _=>measure_almost_everywhere_and hm (hOff i 0) (hOff i 1)).
apply:(@measure_almost_everywhere_mono R X Leb hm _ _ _ hAll)=>x hGood.
split;first by move=>[_ hx].
move=>hChamber;split;last exact:hChamber.
apply:(@unit_scalar_rectangle_box_coordinates R f hUnit x).2=>i.
have hBounds:=andP (hChamber.1 i).
have hAvoid:=hGood i Logic.I.
apply/andP;split.
- by rewrite lt_neqAle eq_sym hAvoid.1 hBounds.1.
- by rewrite lt_neqAle hAvoid.2 hBounds.2.
Qed.
