(** Federer (1969), 3.1.1, p. 211, and 3.1.11, pp. 221-223: iterated
    coordinate partial derivatives
      D_(i_1) ... D_(i_r) F
    of a map F of class infinity on an open subset U of R^m. They exist
    on U, are of class infinity there, coincide with the iterated
    directional derivatives in the directions e_(i_1), ..., e_(i_r), and
    depend linearly on F. Consequently, with
      Lap^j = sum_(i_1, ..., i_j) D_(i_1) D_(i_1) ... D_(i_j) D_(i_j)
    (5.2.10, p. 545), the sum of the iterated partial derivatives over the
    words (i_1, i_1, ..., i_j, i_j) is Lap^j F on U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology normedtype lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct InnerNorm
  HilbertFormCompactness
  NormClassOneUP NormRegularity NormRegularityOperations
  NormedCurveDerivativeUP NormPartialDerivative NormIteratedDirectionalUP
  NormIteratedDirectionalLaws SphereIntegralOpenClass
  EssentialKernelHolderClassOne EllipticSymbolProfile LaplacianOperator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [punctured_norm_limit_add]: Federer 2.9.22, p. 167: the
    limit of a sum of curves is the sum of the limits. *)
Lemma punctured_norm_limit_add (R : realType) (Y : lmodType R)
    (NY : Y -> R) (hNY : is_real_norm NY) (u w : R -> Y) (y z : Y) :
  punctured_norm_limit NY u y -> punctured_norm_limit NY w z ->
  punctured_norm_limit NY (fun t => u t + w t) (y + z).
Proof.
move=> hu hw eps heps.
have he2 : 0 < eps / 2 by rewrite divr_gt0.
have [d1 [hd1 h1]] := hu _ he2.
have [d2 [hd2 h2]] := hw _ he2.
exists (Num.min d1 d2); split; first by rewrite lt_min hd1 hd2.
move=> t /andP [ht0 ht]; move: ht; rewrite lt_min=> /andP [ht1 ht2].
have := h1 t (introT andP (conj ht0 ht1)).
have := h2 t (introT andP (conj ht0 ht2)).
have := real_seminorm_triangle hNY.1 (u t - y) (w t - z).
rewrite addrACA opprD; lra.
Qed.

Section CoordinatePartials.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation e := (@coordinate_basis R m).
Variable Y : lmodType R.
Variable NY : Y -> R.
Hypothesis hNY : is_real_norm NY.

(** Source for [coordinate_partials]: the iterated partial derivative
    D_(i_1) ... D_(i_r) F of Federer 3.1.1, p. 211, and 3.1.11, p. 223,
    for s = (i_1, ..., i_r), where it exists (the value elsewhere is not
    specified). *)
Definition coordinate_partials (F : X -> Y) (s : seq 'I_m) : X -> Y :=
  foldr (fun i g => coordinate_partial_value NY g i) F s.

Lemma coordinate_partials_cat (F : X -> Y) (s s' : seq 'I_m) :
  coordinate_partials F (s ++ s') =
    coordinate_partials (coordinate_partials F s') s.
Proof. by rewrite /coordinate_partials foldr_cat. Qed.

Let quotient_combination (a s : R) (p p' q q' : Y) :
  a *: (s *: (p' - p)) + s *: (q' - q) =
    s *: (a *: p' + q' - (a *: p + q)).
Proof.
by rewrite scalerA mulrC -scalerA -scalerDr scalerBr opprD addrACA.
Qed.

(** Source for [partial_derivative_combination]: Federer 3.1.1,
    p. 211: D_i (sum_l a_l P_l)(x) = sum_l a_l D_i P_l(x). *)
Lemma partial_derivative_combination (I : Type) (r : seq I) (a : I -> R)
    (P : I -> X -> Y) (d : I -> Y) (x : X) (i : 'I_m) :
  (forall l, has_norm_partial_derivative NY (P l) x i (d l)) ->
  has_norm_partial_derivative NY (fun z => \sum_(l <- r) a l *: P l z) x i
    (\sum_(l <- r) a l *: d l).
Proof.
move=> hP; elim: r=> [|l r ih].
  move=> eps heps; exists 1; split=> // t _.
  by rewrite !big_nil subrr scaler0 subrr (real_seminorm_zero hNY.1).
have h := punctured_norm_limit_add hNY
  (punctured_norm_limit_scale hNY (a l) (hP l)) ih.
rewrite big_cons; move: h; congr (punctured_norm_limit _ _ _).
apply: funext=> t; rewrite !big_cons.
exact: quotient_combination.
Qed.

Variable U : X -> Prop.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.

(** Source for [coordinate_partials_smooth]: Federer 3.1.11, p. 221:
    the iterated partial derivatives of a map of class infinity on U
    exist on U and are of class infinity there. *)
Lemma coordinate_partials_smooth (F : X -> Y) (s : seq 'I_m) :
  norm_class_all_orders hN hNY U F ->
  norm_class_all_orders hN hNY U (coordinate_partials F s).
Proof.
move=> hF; elim: s=> [|i s ih] //=.
exact: (open_class_partial_smooth i ih).1.
Qed.

(** Source for [coordinate_partials_directional]: Federer 3.1.11,
    p. 223: on U the iterated partial derivative D_(i_1) ... D_(i_r) F
    is the iterated directional derivative of F in the directions
    e_(i_1), ..., e_(i_r). *)
Lemma coordinate_partials_directional (F : X -> Y) (s : seq 'I_m)
    (x : X) :
  norm_class_all_orders hN hNY U F -> U x ->
  has_norm_iterated_directional NY U F [seq e i | i <- s] x
    (coordinate_partials F s x).
Proof.
move=> hF; elim: s x=> [|i s ih] x hx /=; first by split.
apply: (iterated_partial_step hNY (F := coordinate_partials F s)).
- by move=> z hz; exact: ih.
- exact: hU.
exact: (open_class_partial_smooth i (coordinate_partials_smooth s hF)).2.
Qed.

(** Source for [coordinate_partials_combination]: Federer 3.1.1,
    p. 211, and 3.1.11, p. 223: on U
      D_(i_1) ... D_(i_r) (sum_l a_l F_l) = sum_l a_l D_(i_1) ... D_(i_r) F_l
    for maps F_l of class infinity on U. *)
Lemma coordinate_partials_combination (I : Type) (r : seq I) (a : I -> R)
    (F : I -> X -> Y) (s : seq 'I_m) (x : X) :
  (forall l, norm_class_all_orders hN hNY U (F l)) -> U x ->
  coordinate_partials (fun z => \sum_(l <- r) a l *: F l z) s x =
    \sum_(l <- r) a l *: coordinate_partials (F l) s x.
Proof.
move=> hF; elim: s x=> [|i s ih] x hx //=.
have [d [hd hball]] := hU hx.
have hP l := (open_class_partial_smooth i
  (coordinate_partials_smooth s (hF l))).2 x hx.
have hC := partial_derivative_combination r a hP.
have hA z : N (z - x) < d -> coordinate_partials
    (fun z => \sum_(l <- r) a l *: F l z) s z =
    \sum_(l <- r) a l *: coordinate_partials (F l) s z.
  move=> hz; apply: ih.
  by have := hball (z - x) hz; rewrite addrC subrK.
exact: coordinate_partial_valueE (essential_partial_derivative_local hd hA hC).
Qed.

(** Source for [coordinate_partials_combination_smooth]: Federer
    3.1.11, p. 221: linear combinations of maps of class infinity on U
    are of class infinity on U. *)
Lemma coordinate_partials_combination_smooth (I : Type) (r : seq I)
    (a : I -> R) (F : I -> X -> Y) :
  (forall l, norm_class_all_orders hN hNY U (F l)) ->
  norm_class_all_orders hN hNY U (fun z => \sum_(l <- r) a l *: F l z).
Proof.
move=> hF n; elim: r=> [|l r ih].
  have := @norm_class_constant R X Y N NY hN hNY U 0 n hU.
  by congr (norm_class _ _ _ _ _); apply: funext=> z; rewrite big_nil.
have := norm_class_add (norm_class_scale (a l) (hF l n)) ih.
by congr (norm_class _ _ _ _ _); apply: funext=> z; rewrite big_cons.
Qed.

(** Source for [coordinate_partials_laplacian]: Federer 5.2.10,
    p. 545: Lap F = sum_i D_i D_i F on U for F of class infinity on U. *)
Lemma coordinate_partials_laplacian (F : X -> Y) :
  norm_class_all_orders hN hNY U F ->
  is_laplacian hNY U F
    (fun x => \sum_(i <- enum 'I_m) 1 *: coordinate_partials F [:: i; i] x).
Proof.
move=> hF; split; first exact: hF 2%N.
move=> x hx; exists (fun i => coordinate_partials F [:: i; i] x); split.
  by move=> i; exact: (coordinate_partials_directional [:: i; i] hF hx).
by rewrite big_enum /=; apply: eq_bigr=> i _; rewrite scale1r.
Qed.

(** Source for [iterated_laplacian_agree]: Federer 5.2.10, p. 545: the
    value of Lap^j f is determined on U. *)
Lemma iterated_laplacian_agree (j : nat) (f g g' : X -> Y) :
  is_iterated_laplacian hNY j U f g -> (forall x, U x -> g x = g' x) ->
  is_iterated_laplacian hNY j U f g'.
Proof.
elim: j f=> [|j ih] f /=.
  by move=> h hg x hx; rewrite -hg // h.
by move=> [h [hl hit]] hg; exists h; split=> //; exact: ih hit hg.
Qed.
End CoordinatePartials.

(** Source for [laplacian_words]: the words (i_1, i_1, ..., i_j, i_j)
    of the expansion
      Lap^j = sum_(i_1, ..., i_j) D_(i_1) D_(i_1) ... D_(i_j) D_(i_j),
    Federer 5.2.10, p. 545. *)
Fixpoint laplacian_words (m j : nat) : seq (seq 'I_m) :=
  if j is j'.+1 then
    [seq w ++ [:: i; i] | w <- laplacian_words m j', i <- enum 'I_m]
  else [:: [::]].

Section IteratedLaplacian.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Variable Y : lmodType R.
Variable NY : Y -> R.
Hypothesis hNY : is_real_norm NY.
Variable U : X -> Prop.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.

(** Source for [coordinate_partials_iterated_laplacian]: Federer 5.2.10,
    p. 545: for F of class infinity on U
      Lap^j F = sum_(i_1, ..., i_j) D_(i_1) D_(i_1) ... D_(i_j) D_(i_j) F
    on U. *)
Theorem coordinate_partials_iterated_laplacian (j : nat) (F : X -> Y) :
  norm_class_all_orders hN hNY U F ->
  is_iterated_laplacian hNY j U F
    (fun x => \sum_(w <- laplacian_words m j) coordinate_partials NY F w x).
Proof.
elim: j F=> [|j ih] F hF /=.
  by move=> x _; rewrite big_seq1.
pose LF := fun x => \sum_(i <- enum 'I_m) 1 *: coordinate_partials NY F
  [:: i; i] x.
have hLF : norm_class_all_orders hN hNY U LF.
  apply: (coordinate_partials_combination_smooth hU)=> i.
  exact: coordinate_partials_smooth.
exists LF; split; first exact: coordinate_partials_laplacian.
apply: (iterated_laplacian_agree (ih LF hLF))=> x hx.
rewrite big_allpairs_dep /=; apply: eq_bigr=> w _.
rewrite (coordinate_partials_combination hU _ _ _ _ hx); last first.
  by move=> i; exact: coordinate_partials_smooth.
by apply: eq_bigr=> i _; rewrite scale1r coordinate_partials_cat.
Qed.
End IteratedLaplacian.
