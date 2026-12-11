(** Allard (1972), 3.5(1)(b)–(c), p. 432. Use a
    natural-valued representative of the density on the
    union of the rectifiable pieces of an integral varifold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness NormMetric
  HausdorffMeasure RectifiableSetUP CountablyMeasureRectifiableOperations
  MeasureUP MeasureBasic MeasureIndexedCover MeasureCountableClosure MeasureDensity MeasureDensityUP
  MeasureDensityTransfer MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableAlmostModification
  RadonMeasureUP NonnegativeSum
  MetricDensities PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardRectifiableSum AllardRectifiableSeries AllardRectifiableDensity AllardRectifiableStructure
  AllardIntegralDensity AllardTangentMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardIntegralCarrier.
Variables (R : realType) (n k : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm P)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation H := (@hausdorff_measure R X k).

Theorem allard_integral_carrier_data (V : set GB -> \bar R) :
  is_integral_varifold V ->
  exists W : set X, exists multiplicity : X -> nat,
    [ /\ @is_locally_rectifiable_set R n k W,
      (forall A : set X, (H (W `&` A) <= varifold_weight V A)%E),
      (forall x, ~ W x -> multiplicity x = 0%N),
      is_measure_measurable_function H (real_total_integrand (fun x => ((multiplicity x)%:R : R))) &
      varifold_weight V = measure_with_density H
        (real_total_integrand (fun x => ((multiplicity x)%:R : R))) /\
      measure_almost_everywhere H
        [set x | partial_function_graph (@metric_density R Y k (varifold_weight V))
          x ((multiplicity x)%:R : R)%:E] ].
Proof.
move=> is_V.
have natural_density := allard_3_5_1_c_only_if is_V.
have [is_varifold_V [c [E [Vs [positive_c rectifiable_E pieces weight_V]]]]] := is_V.
pose cR i : R := (c i)%:R.
have positive_cR i : 0 < cR i by rewrite ltr0n.
pose W : set X := \bigcup_i E i.
pose mu := varifold_weight V.
pose theta := @rectifiable_sum_density R n cR E.
have weight : mu = @rectifiable_sum_measure R n k cR E.
  exact: (rectifiable_varifold_weight rectifiable_E pieces weight_V).
have [measure_mu radon_mu] := allard_3_1 is_varifold_V.
have [measure_H _] := @hausdorff_measure_laws R n k.
have dominates (A : set X) : (H (W `&` A) <= mu A)%E.
  rewrite weight /rectifiable_sum_measure.
  apply: le_trans (@measure_indexed_cover R X nat H measure_H (W `&` A)
    setT (fun i => E i `&` A) (countableP _) _ ) _.
  - by move=> x [[i _ hi] hx]; exists i.
  - apply: nonnegative_sum_mono=> i _.
    have c1 : (1 <= (cR i)%:E)%E by rewrite lee_fin ler1n.
    by have h := lee_wpmul2r (measure_nonnegative measure_H (E i `&` A)) c1;
      rewrite mul1e in h.
have locrect_W : @is_locally_rectifiable_set R n k W.
  split.
  - exact: (measure_measurable_countable_union measure_H (countableP _) (fun i _ => (rectifiable_E i).1)).
  - move=> C compact_C; split.
    + apply: (countably_measure_rectifiable_subset
        (E := \bigcup_i (E i `&` C))).
      * by move=> x [[i _ hi] hx]; exists i.
      * apply: (countably_measure_rectifiable_countable_union measure_H (countableP _)).
        by move=> i _; exact: ((rectifiable_E i).2 C compact_C).1.
    + exact: (le_lt_trans (dominates C) (@radon_compact_finite R X mu radon_mu C compact_C)).
have finite_mu C : compact C -> (mu C < +oo)%E.
  exact: (@radon_compact_finite R X mu radon_mu C).
have is_density : measure_almost_everywhere H
    [set x | partial_function_graph (@metric_density R Y k mu) x (theta x)].
  have local_finite C (hc : compact C) := finite_mu C hc.
  rewrite /measure_almost_everywhere -setTD.
  rewrite weight in local_finite *.
  exact: (@rectifiable_sum_density_ae R n k cR E positive_cR rectifiable_E local_finite).
have natural_H : measure_almost_everywhere_on H W
    [set x | exists i : nat, partial_function_graph (@metric_density R Y k mu) x ((i%:R : R)%:E)].
  pose G := [set x | exists i : nat,
    partial_function_graph (@metric_density R Y k mu) x ((i%:R : R)%:E)].
  have zero : mu (~` G) = 0%E := natural_density.
  have h := dominates (~` G).
  rewrite zero in h.
  by apply/eqP; rewrite eq_le (measure_nonnegative measure_H) andbT.
pose number x := if pselect (exists i : nat, theta x = ((i%:R : R)%:E)) is left yes
    then sval (constructive_indefinite_description yes) else 0%N.
have numberE x i : theta x = ((i%:R : R)%:E) -> theta x = ((number x)%:R : R)%:E.
  move=> hi; rewrite /number; case: pselect=> [hex|hn].
  - exact: svalP (constructive_indefinite_description hex).
  - exfalso; apply: hn; by exists i.
have outside_zero x : ~ W x -> theta x = 0%E.
  move=> hx; rewrite /theta /rectifiable_sum_density.
  apply: nonnegative_sum_zero=> i _.
  have outside : ~ E i x by move=> he; apply: hx; exists i.
  by rewrite asboolF.
have natural_weight : measure_almost_everywhere H [set x | theta x = ((number x)%:R : R)%:E].
  have on_W := (measure_almost_everywhere_on_implication _ _ _).1 natural_H.
  apply: (measure_almost_everywhere_mono measure_H _
    (measure_almost_everywhere_and measure_H is_density on_W))=> x [hx hn].
  case: (pselect (W x))=> hw; last exact: (numberE x 0%N (outside_zero x hw)).
  have [i hi] := hn hw.
  exact: (numberE x i (partial_function_single_valued hx hi)).
pose f := @rectifiable_sum_density_function R n cR E.
pose g := real_total_integrand (fun x : X => ((number x)%:R : R)).
have ae : measure_almost_equal H f g.
  apply: (measure_almost_everywhere_mono measure_H _ natural_weight)=> x eq.
  exists (theta x); split; first by [].
  by rewrite real_total_integrand_graph eq.
have density_f : is_measure_density H f mu.
  have measure_series : is_measure (@rectifiable_sum_measure R n k cR E) by rewrite -weight.
  have radon_series : is_radon_measure (@rectifiable_sum_measure R n k cR E) by rewrite -weight.
  have h := @rectifiable_sum_measure_with_density R n k cR E positive_cR rectifiable_E
    measure_series radon_series.
  rewrite weight h; exact: measure_with_density_laws.
have density_g := measure_density_almost_equal measure_H density_f ae.
exists W, number; split=> //.
- move=> x hx.
  have zero := numberE x 0%N (outside_zero x hx).
  have e : ((number x)%:R : R) = 0.
    by apply: EFin_inj; rewrite -zero outside_zero.
  by apply/eqP; rewrite -(@eqr_nat R) e.
- exact: (measurable_function_almost_equal measure_H
    (rectifiable_density_measurable positive_cR rectifiable_E) ae).
- split.
  + apply: funext=> A; exact: (measure_density_unique density_g (measure_with_density_laws _ _) A).
  + apply: (measure_almost_everywhere_mono measure_H _
      (measure_almost_everywhere_and measure_H is_density natural_weight))=> x [hx eq].
    change (partial_function_graph (@metric_density R Y k mu) x ((number x)%:R : R)%:E).
    by rewrite -eq.
Qed.

Theorem allard_integral_carrier (V : set GB -> \bar R) :
  is_integral_varifold V ->
  exists W : set X, exists multiplicity : X -> nat,
    [ /\ @is_locally_rectifiable_set R n k W,
      (forall A : set X, (H (W `&` A) <= varifold_weight V A)%E),
      varifold_weight V = measure_with_density H
        (real_total_integrand (fun x => ((multiplicity x)%:R : R))) &
      measure_almost_everywhere_on H W
        [set x | partial_function_graph (@metric_density R Y k (varifold_weight V))
          x ((multiplicity x)%:R : R)%:E] ].
Proof.
move=> is_V.
have [W [number [rectifiable domination _ _ [weight density]]]] := allard_integral_carrier_data is_V.
exists W, number; split=> //.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
by apply: (measure_almost_everywhere_mono (@hausdorff_measure_is_measure R X k) _ density)=> x hx _.
Qed.

End AllardIntegralCarrier.
