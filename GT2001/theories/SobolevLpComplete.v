(** Gilbarg and Trudinger (2001), §7.5, pp. 153–154.
    Completeness of the scalar Lebesgue norm with total
    representatives, used for the finite derivative family. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric ScalarNormMetricCompleteness
  MeasureUP MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  PartialNormedArithmetic MeasureLpNorm MeasureLpNormAlmostEquality MeasureLpMembershipUP
  MeasureLpComplete MeasureLpConvergence MeasureLpAlmostEquality MeasureLpDistanceLaws
  MeasurableNormedFunctionUP MeasurableNormedBasic MeasurableNormedDifference
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpLattice
  RealErrorOrderLimit ExtendedRealOrderLimit FunctionLatticeSeminormUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevLpComplete.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (real_norm_metric_space GS).
Local Notation G := (@total_scalar_function R X).
Local Notation dist := (@measure_lp_distance R X R^o mu NS p).

Local Lemma scalar_lp_membership f : L f -> is_measure_lp_function mu p (G f).
Proof. exact: (@total_scalar_lp_finite_equivalence R X mu hm p f).1. Qed.

Lemma gt_scalar_lp_total_distance f g :
  L f -> L g -> dist (G f) (G g) = (N (fun x => f x-g x))%:E.
Proof.
move=> hf hg.
have hf' := (scalar_lp_membership hf).2.1.
have hg' := (scalar_lp_membership hg).2.1.
have hDiff := @total_scalar_lp_subtract R X mu hm p%:E f g hf hg.
have hMeas := @measurable_normed_function_subtract R X R^o NS GS mu hm (G f) (G g) hf' hg'.
have hEq : measure_almost_equal mu (partial_vector_subtract (G f) (G g)) (G (fun x => f x-g x)).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ (measure_almost_everywhere_true hm))=> x _.
  exists (f x-g x); split.
  - apply/partial_vector_subtract_graph; by exists (f x), (g x); split=> //; split.
  by [].
have hNorm := @measure_lp_norm_almost_equal R X R^o NS GS mu hm p
  _ _ hp hMeas.1 (scalar_lp_membership hDiff).2.1.1 hEq.
have he := @finite_total_scalar_lp_norm_exact R X mu hm p%:E _ hDiff.
change ((N (fun x => f x-g x))%:E = measure_lp_norm mu NS p (G (fun x => f x-g x))) in he.
by rewrite /measure_lp_distance hNorm -he.
Qed.

Theorem gt_7_5_total_scalar_lp_complete (f : nat -> X -> R) :
  (forall j, L (f j)) ->
  (forall e : R, 0 < e -> exists j, forall i k,
    (j <= i)%N -> (j <= k)%N -> N (fun x => f i x-f k x) < e) ->
  exists u : X -> R, L u /\
    extended_order_limit (fun j => (N (fun x => f j x-u x))%:E) 0.
Proof.
move=> hf hCauchy.
pose g j := G (f j).
have hg j : is_measure_lp_function mu p (g j) := scalar_lp_membership (hf j).
have hC : cauchy_in_lp_norm mu NS p g.
  move=> e he; have [j hj] := hCauchy e he.
  exists j=> i k hi hk.
  by rewrite /g (gt_scalar_lp_total_distance (hf i) (hf k)) lte_fin; exact: hj.
have [h [hh hLim]] := @measure_lp_complete R X R^o NS GS
  (@scalar_norm_metric_complete R) mu hm p g hp hg hC.
have [u [_ [hAlmost huMeas]]] := @measurable_normed_total_representative R X R^o NS GS mu hm h hh.2.1.
have hU := @measure_lp_function_almost_equal R X R^o NS GS mu hm p h (partial_function_total u) hh hAlmost.
have hu : L u := (@total_scalar_lp_finite_equivalence R X mu hm p u).2 hU.
exists u; split=> //.
apply: real_error_extended_order_limit=> e he.
have [j hj] := hLim e he.
exists j=> i hi.
have hMeas : is_measurable_normed_function mu (g i) := (hg i).2.1.
have hDist := hj i hi.
rewrite (measure_lp_distance_symmetric hm hp hMeas hh.2.1)
  (@measure_lp_distance_almost_left R X R^o NS GS mu hm p _ _ _
    hp hh.2.1 huMeas hMeas hAlmost) in hDist.
have h' := @measure_lp_distance_symmetric R X R^o NS GS mu hm p
  (partial_function_total u) (g i) hp huMeas hMeas.
rewrite h' /g (gt_scalar_lp_total_distance (hf i) hu) lte_fin in hDist.
rewrite subr0 ger0_norm; first exact: hDist.
apply: (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm p%:E)).
exact: (@total_scalar_lp_subtract R X mu hm p%:E _ _ (hf i) hu).
Qed.
End SobolevLpComplete.
