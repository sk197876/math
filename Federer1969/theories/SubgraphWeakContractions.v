(** Federer (1969), 4.5.9, p. 488. The fixed smooth contractions in
    the variation bounds pass to the weak limit on compact tests. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentContraction CurrentDegreeTransport CurrentTestFormProduct
  CurrentWeakSequenceLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphWeakContractions.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C m := (@current_space R h2 n U hU m).
Local Notation weak m := (@is_current_weak_sequence_limit R h2 n m U hU).

(** Source for [subgraph_weak_degree_transport]: degree equalities
    such as n+0=n preserve weak convergence in the compact tests of
    Federer 4.5.9, p. 488, by 4.1.7, p. 356. Supporting lemma. *)
Lemma subgraph_weak_degree_transport m q (e : m = q)
    (u : nat -> C m) (T : C m) :
  weak m u T -> weak q
    (fun i => @current_degree_transport R h2 n U hU m q e (u i))
    (@current_degree_transport R h2 n U hU m q e T).
Proof.
move=> hWeak phi eps hEps.
pose psi := @current_test_degree_transport R h2 n U hU q m (esym e) phi.
have [N hN] := hWeak psi eps hEps.
exists N => i hi.
rewrite !current_degree_transport_evaluation -/psi.
exact: hN i hi.
Qed.

(** Source for [subgraph_weak_smooth_contraction]: testing a fixed
    smooth contraction is testing the original current on the wedge
    with a compact form. This gives the weak convergence of the
    contractions used in Federer 4.5.9, p. 488, by 4.1.7, p. 356. *)
Lemma subgraph_weak_smooth_contraction k m
    (a : @current_smooth_space R h2 n U hU k) (u : nat -> C (k + m))
    (T : C (k + m)) :
  weak (k + m) u T -> weak m
    (fun i => @current_contraction R h2 n k m U hU a (u i))
    (@current_contraction R h2 n k m U hU a T).
Proof.
move=> hWeak phi eps hEps.
pose psi := @current_test_form_product R h2 n k m U hU a phi.
have [N hN] := hWeak psi eps hEps.
exists N => i hi.
rewrite !current_contraction_evaluation -/psi.
exact: hN i hi.
Qed.

End SubgraphWeakContractions.
