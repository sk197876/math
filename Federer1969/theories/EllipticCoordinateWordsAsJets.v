(** Federer (1969), 5.2.6, p. 541. The compatible
    coordinate derivatives of the regularization are
    precisely the evaluations of the higher jets used
    in the estimates of 5.2.5. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerNorm HilbertFormCompactness NormRegularity NormDifferentialUP NormDifferentialLocal
  NormHigherDifferentialUP ContinuousMultilinearSealed MultilinearSuccessorArguments
  CurrentMapDifferential EllipticJetFields EllipticJetBallNorm EllipticCoordinateWordHarmonic
  EllipticCoordinateWordDerivatives EllipticIteratedHilbertSquares.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_empty_coordinate_word]: the
    degree-zero word in the finite sets of coordinate
    derivatives in Federer 5.2.5, p. 539. *)
Definition elliptic_empty_coordinate_word m : {ffun 'I_0 -> 'I_m}.
Proof.
have hVoid (i : 'I_0) : False by move: (ltn_ord i); rewrite ltn0.
exact [ffun i => False_rect 'I_m (hVoid i)].
Defined.

(** Source for [elliptic_list_coordinate_word]: the
    coordinate words of Federer 5.2.6, p. 541, indexed
    as in the factorial sum of 5.2.5, p. 539. *)
Fixpoint elliptic_list_coordinate_word m (s : seq 'I_m) :
    {ffun 'I_(size s) -> 'I_m} :=
  match s with
  | [::] => elliptic_empty_coordinate_word m
  | i::w => multilinear_successor_arguments (elliptic_list_coordinate_word w) i
  end.

Section EllipticWordsAsJets.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation Z := (fun q => @ContinuousMultilinear.space R q X Y NX NY GX GY).
Local Notation ev := (fun q => @ContinuousMultilinear.evaluation R q X Y NX NY GX GY).
Local Notation ZN := (fun q => @ContinuousMultilinear.norm R q X Y NX NY GX GY).
Local Notation hZ := (fun q => @ContinuousMultilinear.laws R q X Y NX NY GX GY).
Local Notation e := (@coordinate_basis R m).
Variables (U : set X) (f : seq 'I_m -> X -> Y).
Local Notation D u := (@current_map_differential R m k U u).
Local Notation J q := (@elliptic_jet R m k U (f [::]) q).
Local Notation W q w := (@elliptic_coordinate_word R m k U (f [::]) q w).
Local Notation L q := (@elliptic_jet_ball_length R m k U (f [::]) q).

(** Source for [elliptic_compatible_words_are_jet_values]:
    the all-order local estimates in Federer 5.2.6, p. 541,
    use the same derivatives as the exact jet bounds of 5.2.5,
    pp. 538–539. *)
Lemma elliptic_compatible_words_are_jet_values :
  (forall s, norm_class_all_orders GX GY U (f s)) ->
  (forall s x, U x -> forall i, D (f s) x (e i) = f (i::s) x) ->
  forall s x, U x -> f s x = W (size s) (elliptic_list_coordinate_word s) x.
Proof.
move=> hF hDs s; elim: s=> [|i s ih] x hx.
- have h := (@elliptic_jet_actual R m k U (f [::]) 0%N x (hF [::]) hx).2.
  have hArgs : [ffun j : 'I_0 => e (elliptic_empty_coordinate_word m j)] = [ffun _ : 'I_0 => 0].
    by apply/ffunP=> j; move: (ltn_ord j); rewrite ltn0.
  by rewrite /elliptic_coordinate_word /= hArgs h.
- pose g := W (size s) (elliptic_list_coordinate_word s).
  have hDiff := @current_map_differential_actual R m k U (f s) (hF s) x hx.
  have hSame := @norm_differential_domain_agreement R X Y NX NY GX U (f s) g
    x (D (f s) x) ih hDiff.
  have hGrad := @current_map_differential_unique R m k U g x _ hSame.
  have hValue := @elliptic_coordinate_word_derivative_value R m k Z ev ZN hZ U (f [::])
    (size s) (J (size s)) x (J (size s).+1 x)
    (fun y hy => @elliptic_jet_actual R m k U (f [::]) (size s) y (hF [::]) hy)
    (@elliptic_jet_actual R m k U (f [::]) (size s).+1 x (hF [::]) hx)
    (elliptic_list_coordinate_word s) i.
  by rewrite -(hDs s x hx i) -hGrad hValue.
Qed.

(** Source for [elliptic_compatible_coordinate_bound]:
    any word evaluation is bounded by the square root
    of the full nonnegative sum in Federer 5.2.5, p. 539.
    This gives the coordinate bounds used in 5.2.6, p. 541. *)
Lemma elliptic_compatible_coordinate_bound :
  (forall s, norm_class_all_orders GX GY U (f s)) ->
  (forall s x, U x -> forall i, D (f s) x (e i) = f (i::s) x) ->
  forall s x, U x -> NY (f s x) <= Num.sqrt ((size s)`!%:R)*L (size s) x.
Proof.
move=> hF hD s x hx.
pose q := size s.
pose v := elliptic_list_coordinate_word s.
have hValue := @elliptic_compatible_words_are_jet_values hF hD s x hx.
have hR0 : 0 <= Num.sqrt (q`!%:R)*L q x := mulr_ge0 (sqrtr_ge0 _) (sqrtr_ge0 _).
rewrite -(ler_sqr (inner_norm_nonnegative hY (f s x)) hR0).
rewrite exprMn (sqr_sqrtr (ler0n R (q`!))).
rewrite /elliptic_jet_ball_length elliptic_hilbert_differential_length_factorial_square.
rewrite hValue /elliptic_coordinate_word -/q -/v (bigD1 v) //= lerDl.
by apply: sumr_ge0=> i _; exact: sqr_ge0.
Qed.
End EllipticWordsAsJets.
