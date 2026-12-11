(** Federer (1969), 4.2.28, p. 433. The normalized exterior
    vector of the defining differentials orients a positive-degree
    analytic block, using the original connected component. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  NormAnalyticUP NormAnalyticLocal NormClassOneUP NormRegularity
  FiniteCoordinates
  FunctionalAnalyticSubmanifoldUP FunctionalAnalyticManifold
  AnalyticSubmanifoldUP EuclideanSubmanifoldUP EuclideanSubmanifoldComponents
  SubmanifoldOrientationUP
  AnalyticChainOrientationField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBlockOrientation.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation Equations := ('I_(n - m) -> X -> R).
Local Notation Differentials := (X -> 'I_(n - m) -> Hom X R^o).
Local Notation Presentation := (@is_functional_analytic_presentation R n m).

(** Source for [analytic_block_component_relatively_open]: the
    component B in Federer 4.2.28, p. 433 is relatively open
    in the functional submanifold S of 3.4.5, p. 321. *)
Lemma analytic_block_component_relatively_open (U S : set X) a :
  @is_functional_analytic_submanifold R n m U S ->
  @relatively_open_set XT S (@connected_component XT S a).
Proof.
move=> hS; apply: (@euclidean_submanifold_component_relatively_open
  R n m 1%N S a).
exact: analytic_submanifold_class_one
  (functional_analytic_submanifold_analytic hS).
Qed.

(** Source for [analytic_block_presentation_differentials]: the actual
    differentials Df_i of the analytic defining functions on U, used
    to construct the field of Federer 4.2.28, p. 433. *)
Lemma analytic_block_presentation_differentials (U S : set X)
    (f : Equations) g :
  Presentation U S f g -> exists D : Differentials,
    forall x, U x -> forall i, has_norm_differential NX NS U (f i) x (D x i).
Proof.
move=> hP.
have hChoose i : exists L : X -> Hom X R^o,
    forall x, U x -> has_norm_differential NX NS U (f i) x (L x).
  have hC := norm_analytic_class_all_orders (hP.2.2.1 i) 1%N.
  have [L hL] := (@norm_class_firstP R X R^o NX NS hNX hNS U (f i)).1 hC.
  exists L => x hx.
  exact: (@norm_class_one_differential R X R^o NX NS U (f i) L hL x hx).
have [L hL] := choice hChoose.
exists (fun x i => L i x) => x hx i.
exact: hL i x hx.
Qed.

Hypothesis h2 : (1 + 1 : R) != 0.

(** Source for [analytic_block_component_orienting]: for the given
    defining equations of an analytic block, the exact exterior
    field orients the block as stated in Federer 4.2.28, p. 433. *)
Theorem analytic_block_component_orienting (U S : set X) a
    (f : Equations) g (hP : Presentation U S f g)
    (hmn : (m <= n)%N) (D : Differentials) :
  (0 < m)%N ->
  (forall x, U x -> forall i, has_norm_differential NX NS U (f i) x (D x i)) ->
  let B := @connected_component XT S a in
  @is_submanifold_orienting_field R h2 n m B
    (@analytic_block_field R h2 n m hmn D B).
Proof.
move=> hm hD B.
have hS := (@functional_analytic_presentation_exists R n m U S).2
  (ex_intro _ f (ex_intro _ g hP)).
have [O [hO eB]] := @analytic_block_component_relatively_open U S a hS.
exact: (@analytic_block_field_orienting R h2 n m hmn U S f g hP D hD B O
  hm hO eB).
Qed.

(** Source for [analytic_block_orienting]: every analytic block of
    positive degree has the asserted orientation in Federer 4.2.28,
    p. 433, furnished by one of its defining presentations. *)
Theorem analytic_block_orienting (U B : set X) :
  (0 < m)%N -> @is_functional_analytic_block R n m U B ->
  exists (S : set X) (f : Equations) (g : X -> R) (hmn : (m <= n)%N)
    (D : Differentials),
    [ /\ Presentation U S f g,
      forall x, U x -> forall i, has_norm_differential NX NS U (f i) x (D x i) &
      @is_submanifold_orienting_field R h2 n m B
        (@analytic_block_field R h2 n m hmn D B) ].
Proof.
move=> hm [S [hS [a [_ ->]]]].
have [f [g hP]] := (@functional_analytic_presentation_exists R n m U S).1 hS.
have [D hD] := @analytic_block_presentation_differentials U S f g hP.
exists S, f, g, hP.1, D; constructor=> //.
exact: (@analytic_block_component_orienting U S a f g hP hP.1 D hm hD).
Qed.
End AnalyticChainBlockOrientation.
