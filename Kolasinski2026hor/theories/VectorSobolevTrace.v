(** MK2, Definition 6.2 and Lemma 6.16, pp. 16 and 21–22.
    The vector weak gradient and the zero-trace approximation used
    in the comparison estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts FiniteCoordinates InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormDifferentialUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureRestriction Distributions
  MeasureUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  PartialFunctionBasic TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevTrace.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation e := (@coordinate_basis R m).
Local Notation integral f a :=
  (is_measure_integral mu (real_total_integrand f) (a%:E)).

(** The weak integration-by-parts identity for each source
    coordinate, paired with the original vector-valued tests. *)
Definition mk2_6_2_vector_weak_gradient (u : X -> Y) (Du : X -> H) :=
  forall (i : 'I_m) (theta : DT), exists a : R,
    integral (fun x : T => dot (u x) (grad theta x (e i))) a /\
    integral (fun x : T => dot (Du x (e i)) (tv theta x)) (-a).

Local Notation lpY p f := (total_scalar_lp mu p%:E (fun x : T => NY (f x))).
Local Notation lpH p f := (total_scalar_lp mu p%:E (fun x : T => NH (f x))).
Local Notation lenY p f := (finite_total_scalar_lp_norm mu p%:E (fun x : T => NY (f x))).
Local Notation lenH p f := (finite_total_scalar_lp_norm mu p%:E (fun x : T => NH (f x))).

(** The first Sobolev space in Definition 6.2, keeping a weak
    gradient representative so the integrands can be written. *)
Definition mk2_6_2_vector_w1p (p : R) (u : X -> Y) (Du : X -> H) :=
  is_measure_measurable_function mu (partial_function_total (fun x : T => (u x : TY))) /\
  is_measure_measurable_function mu (partial_function_total (fun x : T => (Du x : TH))) /\
  lpY p u /\ lpH p Du /\ mk2_6_2_vector_weak_gradient u Du.

(** Zero trace means approximation in the full first Sobolev norm
    by compact smooth vector-valued tests, as used in Lemma 6.16. *)
Definition mk2_6_16_vector_w1p_zero_trace (p : R) (u : X -> Y) (Du : X -> H) :=
  mk2_6_2_vector_w1p p u Du /\
  forall eps : R, 0 < eps -> exists theta : DT,
    lpY p (tv theta) /\ lpH p (grad theta) /\
    lpY p (fun x : T => tv theta x - u x) /\
    lpH p (fun x : T => grad theta x - Du x) /\
    lenY p (fun x : T => tv theta x - u x) +
    lenH p (fun x : T => grad theta x - Du x) < eps.

(** The comparison estimate uses the gradient component of the
    approximation in the zero-trace norm. *)
Theorem mk2_6_16_zero_trace_test_sequence (p : R) (u : X -> Y) (Du : X -> H) :
  mk2_6_16_vector_w1p_zero_trace p u Du ->
  exists theta : nat -> DT,
    (forall n, lpH p (grad (theta n))) /\
    (forall n, lpH p (fun x : T => grad (theta n) x - Du x)) /\
    forall eps : R, 0 < eps -> exists j, forall n, (j <= n)%N ->
      lenH p (fun x : T => grad (theta n) x - Du x) < eps.
Proof.
move=> [_ hA].
have hm := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set T).
pose r n := ((n.+1)%:R)^-1 : R.
have hr n : 0 < r n by rewrite /r invr_gt0 ltr0n.
have [theta hp] := choice (fun n => hA (r n) (hr n)).
exists theta; split=> [n|]; first exact: (hp n).2.1.
split=> [n|]; first exact: (hp n).2.2.2.1.
move=> eps he.
pose j := Num.bound eps^-1.
have hj : eps^-1 < j%:R by apply: archi_boundP; rewrite invr_ge0 ltW.
exists j=> n hnj.
have hn : eps^-1 < n.+1%:R.
  apply: lt_le_trans hj _.
  by rewrite ler_nat; exact: leq_trans hnj (leqnSn n).
have hR : r n < eps.
  rewrite /r -div1r ltr_pdivrMr ?ltr0n //.
  by move: hn; rewrite -(ltr_pM2l he) mulfV ?gt_eqF.
have hNonneg : 0 <= lenY p (fun x : T => tv (theta n) x - u x).
  exact: (function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R T mu hm p%:E)
    (hp n).2.2.1).
apply: lt_trans _ hR.
apply: le_lt_trans _ (hp n).2.2.2.2.
by rewrite lerDr.
Qed.
End SobolevTrace.
