(** Federer (1969), 4.2.29, p. 435. Apply 4.2.27 to each
    entire regular component of the current stratum. On the
    open region avoiding earlier strata the finite sum has
    the original current's exact action. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormDifferentialUP EuclideanSubmanifoldUP ConnectedComponentRelativeClosure
  CurrentSpaces CurrentCoefficientNorms CurrentSupportGeometry CurrentBoundary
  HausdorffMeasure MeasureBasic IntegralCurrentClassesUP
  IntegralCurrentLocalClasses
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  AnalyticChainLocalIntegerCoefficient AnalyticChainLocalComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicStratumComparison.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm
  R h2 n m)).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation C := (@current_space R h2 n W hW m).
Local Notation spt := (@current_support R h2 n W hW m).
Local Notation sptBd T := (@current_support R h2 n W hW j
  (@current_boundary R h2 n j W hW T)).
Variables O B : set X.
Variable I : finType.
Variable a : I -> X.
Local Notation G i := (@connected_component XT B (a i)).
Variable (zeta : forall i : I, set_type ((G i) : set XT) -> VT).
Variable Q : I -> C.
Hypothesis ha : forall i, B (a i).
Hypothesis hBSub : @is_euclidean_submanifold R n m 1%N B.
Hypothesis hO : @open XT O.
Hypotheses (hOW : O `<=` W) (hBO : B `<=` O).
Hypothesis hCl : O `&` @closure XT B `<=` B.
Hypothesis hList : B = \bigcup_i G i.
Hypothesis hApart : forall i j x, G i x -> G j x -> i = j.
Hypothesis hQ : forall i,
  @is_submanifold_orienting_field R h2 n m (G i) (@zeta i) /\
  @is_submanifold_orientation_current R h2 n m W hW (G i) (@zeta i) (Q i) /\
  @is_locally_rectifiable_current R h2 n W hW m (Q i) /\
  spt (Q i) `<=` @closure XT (G i).

(** Source for [holomorphic_regular_stratum_comparison]:
    the signed integers in Federer 4.2.29, p. 435, supplied
    by 4.2.27 on the complete connected components. *)
Theorem holomorphic_regular_stratum_comparison (P : C) :
  (m <= n)%N -> @is_locally_rectifiable_current R h2 n W hW m P ->
  sptBd P `<=` W `\` B -> spt P `&` O `<=` B ->
  exists k : I -> int, spt (P - \sum_i (k i)%:~R *: Q i) `<=` W `\` O.
Proof.
move=> hmn hRect hBd hCarrier.
have hPFlat := locally_rectifiable_current_is_integral_flat hRect.
have hCoeff i : exists k : int, spt (P - k%:~R *: Q i) `<=` W `\` (G i).
  have [hZeta [hAction [_ _]]] := hQ i.
  exact: (@analytic_chain_local_integer_coefficient R h2 n j W hW
    B O (a i) hO hOW hBO hBSub (@zeta i) hZeta P (Q i) hPFlat hAction
  hCarrier hBd).
have [k hK] := choice hCoeff.
exists k.
have hRange : (0 < m <= n)%N by apply/andP; split.
apply: (@analytic_chain_local_comparison R h2 n m W hW I O set0
  (fun i => G i) P Q k hRange hO hOW).
- exact: (measure_empty (@hausdorff_measure_is_measure R (inner_metric_space
  hB) m)).
- exact: locally_integral_flat_current_is_locally_flat hPFlat.
- move=> i; exact: locally_integral_flat_current_is_locally_flat
    (locally_rectifiable_current_is_integral_flat (hQ i).2.2.1).
- by move=> i l x _; apply: hApart.
- by move=> x hx; right; rewrite -hList; exact: (@hCarrier x hx).
- move=> i x [hxQ [hxO _]].
  have hxG := (@hQ i).2.2.2 x hxQ.
  have hGB := @connected_component_sub XT B (a i).
  have hxCl := @closureS XT (G i) B hGB x hxG.
  exact: (@connected_component_relative_closure XT B (a i) (ha i) x
    (conj (@hCl x (conj hxO hxCl)) hxG)).
exact hK.
Qed.
End HolomorphicStratumComparison.
