(** Federer (1969), 4.5.9, pp. 482 and 488. The signed boundary of the
    characteristic subgraph current is a cycle by 4.1.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentEvaluation CurrentBoundary
  CurrentExteriorDerivativeSquared
  NormalTopSlabForm
  NormalTopBoundaryValue SubgraphCurrentBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphBoundaryCycle.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation hU := (@normal_top_whole_interior R n).
Variable f : R_n R n -> R.
Local Notation S := (@subgraph_current_boundary R h2 n f).

(** Source for [subgraph_boundary_cycle]: by the definition of S in
    Federer 4.5.9, p. 482, \partial S=0 is the boundary-squared identity
    of 4.1.7, p. 356. Supporting the application of 4.5.8 on p. 489. *)
Lemma subgraph_boundary_cycle :
  @current_boundary R h2 (n + 1) d setT hU S = 0.
Proof.
apply: (@current_values_extensional R h2 (n + 1) d setT hU) => psi.
rewrite current_boundary_evaluation subgraph_current_boundary_value
  current_test_exterior_derivative_squared.
by rewrite !linear0 mulr0.
Qed.

(** Source for [subgraph_boundary_height_zero]: the first boundary
    term of the formula used in Federer 4.5.9, p. 489, vanishes for this
    S because \partial S=0. Supporting lemma. *)
Lemma subgraph_boundary_height_zero :
  @normal_top_boundary_current R h2 d S = 0.
Proof.
by rewrite /normal_top_boundary_current subgraph_boundary_cycle linear0.
Qed.

End SubgraphBoundaryCycle.
