(** Federer (1969), 4.1.28, pp. 385--386:
    the pointwise sum of absolutely summable
    integer terms on one tangent line
    is again an integer term on
    that line. The already proved
    finite-support step makes its original
    pointwise limit an actual finite sum. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric TopologicalGroupUP
  VitaliNonmeasurableSet NonnegativeSum NormedIntegerLineSeries.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [normed_integer_line_pointwise_limit]:
    the signed integer coefficient of
    eta in 4.1.28, p. 386.
    The common tangent line is an
    intermediate algebraic input; the original
    characterization must derive it from
    its carrier tangents. No new
    infinite-vector-sum construction is introduced. *)
Theorem normed_integer_line_pointwise_limit (R : realType)
    (V : lmodType R) (N : V -> R) (hN : is_real_norm N)
    (tau : V) (u : nat -> V) (a : nat -> R)
    (z : real_norm_metric_space hN) :
  N tau = 1 -> (forall i, u i = a i *: tau) ->
  (forall i, @real_integers R (a i)) ->
  (nonnegative_sum setT (fun i => (N (u i))%:E) < +oo)%E ->
  (fun k => (\sum_(i<k) u i : real_norm_metric_space hN)) @ \oo --> z ->
  exists b : R, @real_integers R b /\ z = b *: tau /\ N z = `|b|.
Proof.
move=> hUnit hLine hInteger hFinite hLimit.
have [K hK] := normed_integer_line_series_eventually_zero hN.1 hUnit
  hLine hInteger hFinite.
pose S := fun k => \sum_(i<k) u i.
have hAdded k : S (K+k)%N = S K.
  elim: k => [|k hInduction]; first by rewrite addn0.
  have hIndex : (K <= K+k)%N by rewrite leq_addr.
  rewrite addnS /S big_ord_recr /= (hK _ hIndex) addr0.
  exact hInduction.
have hPrefix j : (K <= j)%N -> S j = S K.
  move=> hJ; have h := hAdded (j-K)%N.
  by rewrite subnKC in h.
have hEventual : \forall j \near \oo,
    [set (S K : real_norm_metric_space hN)] (S j).
  exists K => // j hJ; by rewrite (hPrefix j hJ).
have hClosed : @closed (real_norm_metric_space hN) [set S K].
  exact: @compact_closed (real_norm_metric_space hN) [set S K]
    (@metric_hausdorff R (real_norm_metric_space hN))
    (@compact_set1 (real_norm_metric_space hN) (S K)).
have hProper : ProperFilter (\oo : set_system nat) by typeclasses eauto.
have hMember := @closed_cvg nat (real_norm_metric_space hN) \oo hProper S
  [set S K] hClosed hEventual z hLimit.
have hSame : z = S K := hMember.
pose b := \sum_(i<K) a i.
have hIntegerB : @real_integers R b.
  rewrite /b; apply: big_ind.
  - exact: subgroup_unit (@real_integers_subgroup R).
  - move=> x y hx hy.
    exact: (@subgroup_mul R (+%R : R -> R -> R) -%R 0 (@real_integers R)
      (@real_integers_subgroup R) x y hx hy).
  - move=> i _; exact: hInteger.
have hValue : z = b *: tau.
  rewrite hSame /S /b scaler_suml.
  apply: eq_bigr => i _; exact: hLine.
exists b; split; first exact hIntegerB.
split; first exact hValue.
by rewrite hValue (real_seminorm_scale hN.1) hUnit mulr1.
Qed.
