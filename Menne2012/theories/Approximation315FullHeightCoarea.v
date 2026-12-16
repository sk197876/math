(** Menne (2010), proof of Lemma 3.15(6), inequality (I), p. 396.
    Apply the coarea bound to the good region itself. On the full
    fibres the short-fibre term vanishes. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanProjectionMetric EuclideanProjectionSpace EuclideanLebesgueDimensions Hom
  MetricSubsetBackground MetricClosedBalls MeasureUP MeasureBasic TopologicalBorel BorelFamilyBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalWeightRegularity.
From Menne2012 Require Import Approximation315Function Approximation315Null
  Approximation315CoareaEstimate Approximation315CoareaCompact.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FullHeightCoarea.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Y0 := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation point := (@grassmann_bundle_point R (n+m) n).
Local Notation L := (@euclidean_lebesgue_measure R n).
Variable p : orthogonal_projection_metric_space R (n+m) n.
Local Notation P := (hom_of_linear (euclidean_projection_linear p)).
Local Notation f := (euclidean_projection_linear p : X -> Y0).
Variable U : set X.
Variable V : set (@metric_subset R GB (point @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation nu := (@menne_3_15_local_jacobian_measure R (n+m) n p U V).
Variables (A : set X) (Q : nat) (a : X) (r : R).
Local Notation D := (metric_closed_ball (f a) r).
Local Notation full := (@menne_3_15_Y R n m mu P A Q a r).
Local Notation short := (@menne_3_15_Z R n m P U V A Q a r).

Theorem menne_3_15_good_coarea_bound (c : R) :
  open U -> is_local_integral_varifold V -> (mu U < +oo)%E ->
  (0 < Q)%N -> 0 <= r -> 0 < c <= 1 ->
  borel_set A -> A `<=` U -> (forall x, A x -> D (f x)) ->
  measure_measurable L full -> measure_measurable L short ->
  L (D `\` (full `|` short)) = 0%E ->
  (forall E, borel_set E -> E `<=` A -> (c%:E * mu E <= nu E)%E) ->
  forall W, (c%:E * mu (A `&` (f @^-1` W)) <=
      (Q%:R)%:E * L (full `&` W) + (Q.-1%:R)%:E * L (short `&` W))%E.
Proof.
move=> open_U integral_V finite_U Q0 r0 c_range borel_A A_U projected
  meas_full meas_short exceptional lower W.
have measure_mu := allard_local_weight_is_measure integral_V.1.
have estimate := @menne_3_15_coarea_estimate R n m p U V A set0 Q a r c open_U
  integral_V finite_U Q0 r0 c_range borel_A (open_borel_set (@open0 X)) (sub0set _) A_U projected.
rewrite setD0 in estimate.
have h := estimate meas_full meas_short exceptional lower W.
by rewrite set0I (measure_empty measure_mu) add0e in h.
Qed.

Theorem menne_3_15_height_full_superlevel (c : R) (H : set X) (d : X -> R) (g : Y0 -> R) :
  is_measure mu -> (1/2 : R) <= c ->
  (forall W, W `<=` full -> (c%:E * mu (A `&` (f @^-1` W)) <= (Q%:R)%:E * L W)%E) ->
  (forall x, H x -> full (f x) -> A x /\ d x <= g (f x)) ->
  forall t : R,
  (mu ((H `&` (f @^-1` full)) `&` [set x | (t < d x)%R]) <=
    ((2*Q%:R : R)%:E) * L (full `&` [set y | (t < g y)%R]))%E.
Proof.
move=> measure_mu half coarea near t.
pose W := full `&` [set y | (t < g y)%R].
have W_full : W `<=` full by move=> y [].
have contained : ((H `&` (f @^-1` full)) `&` [set x | (t < d x)%R]) `<=` A `&` (f @^-1` W).
  move=> x [[Hx full_x] tx]; have [Ax dx] := near x Hx full_x.
  by split=> //; split=> //; exact: lt_le_trans tx dx.
apply: le_trans (measure_mono measure_mu contained) _.
have coarea_W := coarea W W_full.
have two0 : (0 : R) <= 2 by rewrite ler0n.
have two_c : (1 : R) <= 2*c.
  lra.
have one_c : (1 <= (2*c)%:E)%E by rewrite lee_fin.
have bound := lee_wpmul2r (measure_nonnegative measure_mu (A `&` (f @^-1` W))) one_c.
rewrite mul1e EFinM -muleA in bound.
apply: le_trans bound _.
rewrite EFinM -muleA.
by apply: lee_wpmul2l coarea_W; rewrite lee_fin.
Qed.

End FullHeightCoarea.
