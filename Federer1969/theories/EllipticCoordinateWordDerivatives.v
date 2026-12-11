(** Federer (1969), 5.2.5, p. 539, the coordinate-word decomposition
    of the differential and of its first derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanStiefelInnerSplitting
  InnerNorm HilbertFormCompactness HomInnerCoordinates
  ContinuousMultilinearUP ContinuousMultilinearEvaluationBound
  NormDifferentialUP NormDifferentialFiniteCalculus NormHigherDifferentialUP
  NormHigherDifferentialFields CurrentMapDifferential
  MultilinearArguments MultilinearSuccessorArguments
  SobolevHilbertDifferential EllipticIteratedHilbertSquares.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_coordinate_words_successor_sum]:
    the word sum in Federer 5.2.5, p. 539, decomposes by
    the earlier word and the last coordinate. *)
Lemma elliptic_coordinate_words_successor_sum (R : realType) m i
    (F : {ffun 'I_i.+1 -> 'I_m} -> R) :
  (\sum_(w : {ffun 'I_i.+1 -> 'I_m}) F w) =
    \sum_(s : {ffun 'I_i -> 'I_m}) \sum_(j < m)
      F (multilinear_successor_arguments s j).
Proof.
pose J (sj : {ffun 'I_i -> 'I_m} * 'I_m) :=
  multilinear_successor_arguments sj.1 sj.2.
pose K (u : {ffun 'I_i.+1 -> 'I_m}) :=
  let v := multilinear_arguments_cast (esym (addn1 i)) u in
  (multilinear_arguments_left v, multilinear_arguments_right v ord0).
have hJ : bijective J.
  exists K.
  - move=>[s j]; rewrite /J /K /multilinear_successor_arguments /=.
    by rewrite multilinear_arguments_cast_inverse multilinear_arguments_left_join
      multilinear_arguments_right_join ffunE.
  - move=>u; rewrite /J /K /multilinear_successor_arguments /=.
    pose v := multilinear_arguments_cast (esym (addn1 i)) u.
    have he : [ffun _ : 'I_1 => multilinear_arguments_right v ord0] =
        multilinear_arguments_right v.
      by apply/ffunP=> j; rewrite ffunE (ord1 j).
    rewrite -/v he multilinear_arguments_join_split /v.
    apply/ffunP=> j; rewrite /multilinear_arguments_cast !ffunE.
    congr (u _); exact: val_inj.
by rewrite (reindex J (onW_bij _ hJ)) pair_bigA.
Qed.

(** Source for [elliptic_basis_arguments_successor]:
    apply the normalized coordinate basis to a word of directions
    before or after adjoining the last direction in Federer
    5.2.5, p. 539. *)
Lemma elliptic_basis_arguments_successor (X : Type) m i (e : 'I_m -> X)
    (s : {ffun 'I_i -> 'I_m}) (j : 'I_m) :
  multilinear_successor_arguments [ffun a => e (s a)] (e j) =
    [ffun a => e (multilinear_successor_arguments s j a)].
Proof.
rewrite /multilinear_successor_arguments.
have he : [ffun _ : 'I_1 => e j] = [ffun b => e ([ffun _ : 'I_1 => j] b)].
  by apply/ffunP=> b; rewrite !ffunE.
rewrite he elliptic_basis_arguments_join.
by apply/ffunP=>a; rewrite /multilinear_arguments_cast !ffunE.
Qed.

Section CoordinateWordDerivatives.
Variables (R : realType) (m n : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m n)).
Local Notation e := (@coordinate_basis R m).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variables (Z : nat -> lmodType R)
  (ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y) (ZN : forall i, Z i -> R).
Hypothesis hZ : forall i, is_continuous_multilinear_space NX NY (@ev i) (@ZN i).
Variables (A : set X) (f : X -> Y) (i : nat) (D : X -> Z i).
Local Notation W := ({ffun 'I_i -> 'I_m}).
Local Notation value s := (fun x => @ev i [ffun j => e (s j)] (D x)).
Local Notation gradient s := (@current_map_differential R m n A (value s)).

(** Source for [elliptic_coordinate_word_derivative_value]:
    the derivative of a coordinate word of f in Federer 5.2.5,
    p. 539, is the coordinate derivative with the last
    direction appended. This evaluates the original derivative
    graphs on A using the recursion in 3.1.11, p. 219. *)
Lemma elliptic_coordinate_word_derivative_value (x : X) (z : Z i.+1) :
  (forall y, A y -> has_norm_higher_differential NX ev ZN A f i y (D y)) ->
  has_norm_higher_differential NX ev ZN A f i.+1 x z ->
  forall (s : W) (j : 'I_m),
    gradient s x (e j) =
    @ev i.+1 [ffun k => e (multilinear_successor_arguments s j k)] z.
Proof.
move=> hD hz s j.
have [L [hL hEval]] := @norm_higher_differential_field_step_elim R X Y
  NX hNX Z ev ZN A f i D x z hD hz.
pose M := @ev i [ffun k => e (s k)].
have hM : norm_bounded_linear (@ZN i) NY M.
  exact: (@continuous_multilinear_evaluation_bounded R i X Y (Z i) NX NY hNX
    (@ev i) (@ZN i) (hZ i) [ffun k => e (s k)]).
have hDiff := norm_differential_postcompose hNX hL hM.
have hActual := @current_map_differential_unique R m n A (value s) x
  (hom_comp M L) hDiff.
rewrite hActual hom_compE /M hEval.
by rewrite elliptic_basis_arguments_successor.
Qed.

(** Source for [elliptic_coordinate_word_gradient_squares]:
    summing the square Hilbert norms of the coordinate-word
    gradients in Federer 5.2.5, p. 539, gives (i+1)!
    times the squared length of the actual (i+1)st differential. *)
Lemma elliptic_coordinate_word_gradient_squares (x : X) (z : Z i.+1) :
  (forall y, A y -> has_norm_higher_differential NX ev ZN A f i y (D y)) ->
  has_norm_higher_differential NX ev ZN A f i.+1 x z ->
  (\sum_(s : W) (NH (gradient s x))^+2) =
    i.+1`!%:R * (sobolev_hilbert_differential_length (@euclidean_inner_productP R n)
      e (@ev i.+1) z)^+2.
Proof.
move=>hD hz.
rewrite elliptic_hilbert_differential_length_factorial_square
  elliptic_coordinate_words_successor_sum.
apply: eq_bigr=>s _.
rewrite inner_norm_sqr /euclidean_hom_inner_product.
rewrite (@hom_inner_orthonormal_sum R X Y _ _
  (@euclidean_inner_productP R m) (@euclidean_inner_productP R n)
  m e (@coordinate_basisP R m) m e (@coordinate_basisP R m)
  (@euclidean_coordinate_orthonormal_family R m)).
apply: eq_bigr=>j _.
change ((@euclidean_inner_product R n) (gradient s x (e j)) (gradient s x (e j)) =
  (NY (@ev i.+1 [ffun k => e (multilinear_successor_arguments s j k)] z))^+2).
rewrite (@elliptic_coordinate_word_derivative_value x z hD hz s j).
by rewrite inner_norm_sqr.
Qed.
End CoordinateWordDerivatives.
