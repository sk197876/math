(** Federer (1969), 4.2.6, p. 404: the exceptional set of the estimate
    ||D sigma_m(x)|| <= (1 + m)/u_m(x).  Supporting results: the points
    x of R^n with some integer coordinate, or with two coordinates at
    equal distance from the even integers, form an L^n null set.  The
    set lies in countably many hyperplanes x_i = k and
    x_i +- x_j = k (k integer), and each of them is the preimage of a
    coordinate hyperplane under a linear shear, so that 2.7.16 and the
    coordinate hyperplane nullity of 2.6.5 apply.  Federer reaches the
    same exceptional set through the boundaries of the images xi(B),
    xi in Xi, which are contained in the same hyperplanes. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions EuclideanLebesgueLinear
  EuclideanCoordinateHyperplaneNull
  CubicalSkeletonParity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalShear.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Implicit Types (x y : X) (i j : 'I_n) (b : R).

(** Supporting: the shear x |-> x + b x_j e_i. *)
Definition cubical_shear i j b x : X :=
  [ffun l => if l == i then x l + b * x j else x l].

Lemma cubical_shear_is_linear i j b : linear (cubical_shear i j b).
Proof.
move=> a x y; apply/ffunP=> l; rewrite /cubical_shear !ffunE.
by case: (l == i); rewrite ?ffunE //; rewrite mulrDr mulrCA addrACA -mulrDr.
Qed.

HB.instance Definition _ i j b :=
  GRing.isLinear.Build R X X *:%R (cubical_shear i j b)
    (cubical_shear_is_linear i j b).

Lemma cubical_shearK i j b : i != j ->
  cancel (cubical_shear i j b) (cubical_shear i j (- b)).
Proof.
move=> hij x; have hji : (j == i) = false by rewrite eq_sym (negbTE hij).
apply/ffunP=> l; rewrite /cubical_shear !ffunE hji.
by case: (l == i)=> //; rewrite mulNr addrK.
Qed.

(** Supporting: the affine hyperplanes x_i + b x_j = c, i != j, are
    L^n null. *)
Lemma cubical_shear_hyperplane_null i j b (c : R) : i != j ->
  @euclidean_lebesgue_measure R n [set x | x i + b * x j = c] = 0%E.
Proof.
move=> hij.
have hK := cubical_shearK b hij.
have hK' : cancel (cubical_shear i j (- b)) (cubical_shear i j b).
  by have := cubical_shearK (- b) hij; rewrite opprK.
have [d [_ _ hS]] := euclidean_linear_pushforward_scale
  (f := cubical_shear i j b) (g := cubical_shear i j (- b)) hK hK'.
have h0 := hS [set y | y i = c].
rewrite euclidean_coordinate_hyperplane_null mule0 in h0.
rewrite -h0; congr (euclidean_lebesgue_measure _ _).
by apply/seteqP; split=> x; rewrite /= /cubical_shear ffunE eqxx.
Qed.

End CubicalShear.

Section CubicalGenericPoints.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Implicit Types (x : X).

(** Supporting: the generic points used for the differential of
    sigma_m: no integer coordinate, and pairwise distinct distances of
    the coordinates from the even integers. *)
Definition cubical_generic_point x : Prop :=
  (forall i, ~~ (x i \is a Num.int)) /\
  (forall i j, i != j ->
    cubical_even_distance (x i) != cubical_even_distance (x j)).

Let J := ('I_n * 'I_n * bool * int)%type.

Let exceptional (p : J) : set X :=
  let: (i, j, b, k) := p in
  if i == j then [set x | x i = k%:~R]
  else [set x | x i + (if b then 1 else -1) * x j = k%:~R].

Let exceptional_null p : Leb (exceptional p) = 0%E.
Proof.
case: p=> [[[i j] b] k] /=; case: eqP=> [_|/eqP hij].
- exact: euclidean_coordinate_hyperplane_null.
- exact: cubical_shear_hyperplane_null.
Qed.

(** Source for [cubical_generic_point_almost]: L^n almost all points are
    generic, supporting Federer 4.2.6, p. 404. *)
Lemma cubical_generic_point_almost :
  measure_almost_everywhere Leb [set x | cubical_generic_point x].
Proof.
have hm := euclidean_lebesgue_is_measure R n.
have hU : Leb (\bigcup_(p in [set: J]) exceptional p) = 0%E.
  apply: (measure_null_countable_union hm (countableP _))=> p _.
  exact: exceptional_null.
apply: (measure_null_subset hm _ hU)=> x /= hx.
have [[i hi]|hint] := pselect (exists i, x i \is a Num.int).
- case/intrP: hi=> k hk.
  by exists (i, i, true, k)=> //=; rewrite eqxx.
- have hint' : forall i, ~~ (x i \is a Num.int).
    by move=> i; apply/negP=> h; apply: hint; exists i.
  have [[i [j [hij he]]]|hne] := pselect (exists i j, i != j /\
      cubical_even_distance (x i) = cubical_even_distance (x j)).
  + rewrite /cubical_even_distance in he.
    have hei := cubical_even_int (cubical_even_round_even (x i)).
    have hej := cubical_even_int (cubical_even_round_even (x j)).
    case/intrP: hei=> ki hki; case/intrP: hej=> kj hkj.
    move: he; rewrite hki hkj=> he.
    have [hp|hn] : x i - ki%:~R = x j - kj%:~R \/
        x i - ki%:~R = - (x j - kj%:~R).
      move: he; set a := x i - _; set c := x j - _.
      have [ha|ha] := lerP 0 a; have [hc|hc] := lerP 0 c;
        rewrite ?(ger0_norm ha) ?(ltr0_norm ha) ?(ger0_norm hc)
          ?(ltr0_norm hc)=> e.
      * by left.
      * by right.
      * by right; rewrite -e opprK.
      * by left; apply: oppr_inj.
    * exists (i, j, false, ki - kj)=> //=; rewrite (negbTE hij) /=.
      by rewrite intrB; lra.
    * exists (i, j, true, ki + kj)=> //=; rewrite (negbTE hij) /=.
      by rewrite intrD; lra.
  + exfalso; apply: hx; split=> // i j hij; apply/eqP=> he.
    by apply: hne; exists i, j.
Qed.

End CubicalGenericPoints.
