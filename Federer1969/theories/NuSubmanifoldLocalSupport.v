(** Federer (1969), 4.1.24, p. 381, and 4.2.26, pp. 425, 432.
    The modular support of a locally integral flat current is
    obtained from its ordinary integral flat germs. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology InnerNorm
  HilbertFormCompactness AlternatingForms FunctionalSupportRelativeClosed
  CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentSupportLinearUnion CurrentSupportNegate
  IntegralCurrentClassesUP FlatChainsModNuCongruence
  FlatChainsModNuRepresentative NuSubmanifoldModularSupportLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldLocalSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C m := (@current_space R h2 n U hU m).
Local Notation GIF m := (@is_integral_flat_current R h2 n U hU m).
Local Notation spt m := (@current_support R h2 n U hU m).
Local Notation sptNu m := (@nu_support R h2 n U hU nu m).
Local Notation bd j := (@current_boundary R h2 n j U hU).

(** Source for [nu_local_integral_flat_support]:
    The p. 425 class support read in the ordinary local integral flat
    germ of 4.1.24, p. 381, for the extension on p. 432. *)
Definition nu_local_integral_flat_support m (T : C m) : set X :=
  [set x | U x /\ exists S : C m,
    GIF m S /\ ~ spt m (T - S) x /\ sptNu m S x].

(** Source for [nu_local_integral_flat_support_germ]:
    Two representative currents of the same ordinary germ give the
    same p. 425 support at its point. *)
Lemma nu_local_integral_flat_support_germ m (T S : C m) (x : X) :
  U x -> GIF m S -> ~ spt m (T - S) x ->
  (nu_local_integral_flat_support T x <-> sptNu m S x).
Proof.
move=> hX hSI hTS; split.
- move=> [_ [Q [hQI [hTQ hQ]]]].
  have hD : ~ spt m (Q - S) x.
    have e : Q - S = (T - S) + (-1) *: (T - Q)
      by rewrite scaleN1r opprB (addrC (T - S) (Q - T)) addrA subrK.
    move=> h; rewrite e addrC in h.
    have hUnion := @current_support_linear_union R h2 n m U hU (-1)
      (T - Q) (T - S).
    by case: (hUnion x h)=> hAt; [exact: hTQ hAt|exact: hTS hAt].
  exact: ((@nu_submanifold_modular_support_local R h2 n nu m U hU Q S x
    hQI hSI hD).1 hQ).
move=> hS; split; first exact hX.
by exists S.
Qed.

(** Source for [nu_local_integral_flat_germ_neighbourhood]:
    The local ambient open neighbourhood of an ordinary current germ
    of 4.1.1, p. 344. On this neighbourhood the preceding point rule
    gives the entire modular support comparison. *)
Lemma nu_local_integral_flat_germ_neighbourhood m (T S : C m) (x : X) :
  U x -> GIF m S -> ~ spt m (T - S) x ->
  exists W : set XT, open W /\ W x /\ W `<=` U /\
    forall y, W y ->
      (nu_local_integral_flat_support T y <-> sptNu m S y).
Proof.
move=> hx hSI hNo.
have [K [hK eK]] := @functional_support_relative_closed R X
  (A_m X R^o m) NX hNX U (@current_test_space R h2 n U hU m)
  (@current_test_value R h2 n U hU m) (@current_value R h2 n U hU m (T - S)).
change (spt m (T - S) = U `&` K) in eK.
have hOpenU : @open XT U.
  rewrite openE=> y hy.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX U y).1 (@hU y hy).
exists (U `&` ~` K); split; first exact: openI hOpenU (closed_openC hK).
split.
  split=> // hIn; apply: hNo.
  by rewrite eK; split.
split; first by move=> y hy; exact hy.1.
move=> y [hyU hyK]; apply: nu_local_integral_flat_support_germ hyU hSI _.
by rewrite eK; move=> [_ hIn]; exact: hyK hIn.
Qed.

(** Source for [nu_local_integral_flat_boundary_support_germ]:
    The boundary germ is represented by the ordinary boundary of a
    local integral flat witness, by 4.1.7 and 4.1.24. *)
Lemma nu_local_integral_flat_boundary_support_germ j (T S : C j.+1) (x : X) :
  U x -> GIF j.+1 S -> ~ spt j.+1 (T - S) x ->
  (nu_local_integral_flat_support (bd j T) x <-> sptNu j (bd j S) x).
Proof.
move=> hx hSI hNo.
apply: (nu_local_integral_flat_support_germ hx
  (nu_global_boundary_integral_flat hSI)) _.
move=> hAt; apply: hNo.
apply: (@current_boundary_support_subset R h2 n j U hU (T - S)).
by rewrite raddfB.
Qed.
End NuSubmanifoldLocalSupport.
