(** Federer (1969), 4.3.6, p. 443: mass approximation of rectifiable
    sources and the slice mass estimate yield mass approximation of
    their slices outside a single null set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds PartialFunctionBasic ZeroUpperIntegral
  ExtendedRealOrderTopology ExtendedRealReciprocalBounds SlicePropertiesFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

(** Source for [slice_mass_approximation_almost]: the upper-integral
    inference in Federer 4.3.6, p. 443, by 2.4.3 and countable
    null unions. Each nonnegative error family has an arbitrarily
    small member at almost every point if its upper integrals have
    infimum zero. Supporting lemma. *)
Lemma slice_mass_approximation_almost (R : realType) (Y : choiceType)
    (mu : set Y -> \bar R) (hm : is_measure mu)
    (F : nat -> Y -> extended_real_line R) :
  (forall i y, 0 <= F i y) ->
  (forall e : R, (0 < e)%R -> exists i,
    measure_upper_integral mu (partial_function_total (F i)) <= e%:E) ->
  measure_almost_everywhere mu [set y | forall e : R, (0 < e)%R ->
    exists i, F i y < e%:E].
Proof.
move=> hNonneg hSmall.
pose delta j : R := ((j.+1%:R)^-1)%R.
have hDelta j : (0 < delta j)%R by rewrite /delta invr_gt0 ltr0n.
pose Good j := [set y | exists i, F i y <= (delta j)%:E].
have hGood j : measure_almost_everywhere mu (Good j).
  rewrite /measure_almost_everywhere.
  apply: (@slice_null_from_bounds R _ (delta j) (hDelta j)).
    exact: measure_nonnegative.
  move=> a.
  have [i hi] := hSmall (delta a) (hDelta a).
  have hSet : (~` Good j) `<=` [set y | (delta j)%:E < F i y].
    move=> y hy; change ((delta j)%:E < F i y).
    rewrite ltNge; apply/negP=> hle.
    by apply: hy; exists i.
  have hMono := measure_mono hm hSet.
  have hPos : 0 <= (delta j)%:E by rewrite lee_fin; exact: ltW (hDelta j).
  apply: le_trans (lee_wpmul2l hPos hMono) _.
  apply: le_trans _ hi.
  exact: (@nonnegative_upper_integral_superlevel_bound R Y mu hm
    (F i) (delta j) (hNonneg i) (hDelta j)).
have hAll := measure_almost_everywhere_countable hm (countableP [set: nat])
  (fun j (_ : True) => hGood j).
apply: (measure_almost_everywhere_mono hm _ hAll).
move=> y hy e he.
have [j hj] := positive_reciprocal_nat_small he.
have [i hi] := hy j Logic.I.
exists i; apply: le_lt_trans hi _.
by rewrite lte_fin.
Qed.
