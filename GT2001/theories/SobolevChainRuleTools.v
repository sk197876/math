(** Gilbarg and Trudinger (2001), proof of Lemma 7.5, pp. 151–152,
    applied to maps into R^k. Auxiliary facts used in that proof: the
    measurability of the composite functions, the bound |f(y) - f(z)|
    <= M |y - z| for f with bounded derivative (“f' bounded”), and the
    continuity of the partial derivatives of f. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP
  NormClassZeroTopology NormOpenDomainLaws FiniteCoordinates
  LinearBasis FiniteDualDimension FiniteCoordinateMeasurability
  EuclideanTraceContinuity
  EuclideanCoordinateHom EuclideanCoordinateMetric EuclideanCoordinateTopology
  NormDifferentialConvexBound InnerConvex MeasureUP MeasureBasic
  MeasureRestriction MeasurableFunctionUP MeasurableTotalBasic
  MeasurableTotalRealAddition ScalarRemainderMeasurability TotalScalarLpUP
  TotalScalarMeasurability BorelFunctionBasic BorelRegularMeasureUP
  RestrictedFunctionMeasurability EuclideanDistributionMeasureContext
  RealMetricBackground LocalUniquenessExample PartialFunctionBasic
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionPreimages.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChainRuleMeasurability.
Variables (R : realType) (k : nat).
Local Notation Y := (R_n R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation YT := (real_norm_metric_space GY).
Local Notation ST := (real_norm_metric_space GS).
Variables (Z : choiceType) (nu : set Z -> \bar R).
Hypothesis hnu : is_measure nu.
Local Notation RM f :=
  (is_measure_measurable_function nu
    (partial_function_total (f : Z -> real_line_metric R))).

(** Source for [gt_7_5_vector_measurable]: measurability of u from that
    of its coordinates, as used for the composite f(u) in the proof of
    Lemma 7.5, p. 151; Federer 2.3.2(7). *)
Lemma gt_7_5_vector_measurable (u : Z -> Y) :
  (forall j, RM (fun x => u x j)) ->
  is_measure_measurable_function nu
    (partial_function_total (fun x => (u x : YT))).
Proof.
move=> hu.
apply: (@finite_coordinate_field_measurable R Z Y NY GY k
  (@coordinate_basis R k) (@coordinate_basisP R k) nu hnu u)=> j.
have e : (fun x => ((dual_basis (@coordinate_basisP R k) j (u x) : R)
    : real_line_metric R)) = (fun x => (u x j : real_line_metric R)).
  by apply: funext=> x; rewrite euclidean_coordinate_dual_basis.
by rewrite e; exact: hu.
Qed.

(** Source for [gt_7_5_class_zero_compose_measurable]: the composite
    f(u) of the proof of Lemma 7.5, p. 151, is measurable for continuous
    f and measurable u; Federer 2.3.2(2). *)
Lemma gt_7_5_class_zero_compose_measurable (F : Y -> R^o) (u : Z -> Y) :
  norm_class_zero NY NS setT F ->
  is_measure_measurable_function nu
    (partial_function_total (fun x => (u x : YT))) ->
  RM (fun x => F (u x)).
Proof.
move=> hF hu.
apply: (total_scalar_real_measurable hnu).
have hc : continuous (fun y : YT => (F y : ST)).
  move=> y.
  exact: (@norm_class_zero_continuous_at R Y R^o NY NS GY GS setT F y hF
    Logic.I).
exact: (@measurable_total_borel_postcomposition R Z YT ST nu hnu
  (fun x => (u x : YT)) (fun y => (F y : ST)) hu
  (continuous_borel_function hc)).
Qed.

(** Source for [gt_7_5_sum_measurable]: finite sums of measurable
    functions are measurable, Federer 2.3.3, as used for the
    coordinate sums in the proof of Lemma 7.5, p. 151. *)
Lemma gt_7_5_sum_measurable (I : Type) (s : seq I) (F : I -> Z -> R) :
  (forall j, RM (F j)) -> RM (fun x => \sum_(j <- s) F j x).
Proof.
move=> hF; elim: s=> [|j s ih].
  have e : (fun x : Z => (\sum_(j <- [::]) F j x : real_line_metric R)) =
      (fun _ : Z => ((0 : R) : real_line_metric R)).
    by apply: funext=> x; rewrite big_nil.
  by rewrite e; exact: (measurable_total_constant hnu).
have e : (fun x : Z => (\sum_(j0 <- j :: s) F j0 x : real_line_metric R)) =
    (fun x => (F j x + \sum_(j0 <- s) F j0 x : real_line_metric R)).
  by apply: funext=> x; rewrite big_cons.
by rewrite e; exact: (measurable_total_real_add hnu (hF j) ih).
Qed.
End ChainRuleMeasurability.

Section ChainRuleCoordinateBounds.
Variables (R : realType) (k : nat).
Local Notation Y := (R_n R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation ey := (@coordinate_basis R k).

(** Source for [gt_7_5_coordinate_le_norm]: |v_j| <= |v| in R^k, used
    to compare the coordinatewise convergence of the proof of Lemma 7.5,
    p. 151, with convergence in R^k. *)
Lemma gt_7_5_coordinate_le_norm (v : Y) (j : 'I_k) : `|v j| <= NY v.
Proof.
have h := euclidean_coordinate_bound v j.
by rewrite euclidean_coordinate_unit_norm mulr1 in h.
Qed.

(** Source for [gt_7_5_norm_le_coordinate_sum]: |v| <= sum_j |v_j| in
    R^k, the converse comparison. *)
Lemma gt_7_5_norm_le_coordinate_sum (v : Y) : NY v <= \sum_j `|v j|.
Proof.
rewrite -{1}(euclidean_coordinate_expansion v).
apply: le_trans (real_seminorm_sum GY.1 _) _.
apply: ler_sum=> j _.
by rewrite (real_seminorm_scale GY.1) euclidean_coordinate_unit_norm mulr1.
Qed.

(** Source for [gt_7_5_hom_coordinate_sum]: a linear form on R^k is
    the sum of its partial derivatives times the coordinates, the chain
    rule formula D(f(u)) = sum_j D_j f(u) D u_j behind Lemma 7.5, p. 151. *)
Lemma gt_7_5_hom_coordinate_sum (L : Hom Y R^o) (v : Y) :
  L v = \sum_j v j * L (ey j).
Proof.
rewrite -{1}(euclidean_coordinate_expansion v) linear_sum.
by apply: eq_bigr=> j _; rewrite linearZ.
Qed.

(** Source for [gt_7_5_hom_partials_bound]: bounded partial derivatives
    bound the linear form, “f' bounded” in Lemma 7.5, p. 151. *)
Lemma gt_7_5_hom_partials_bound (L : Hom Y R^o) (M : R) :
  (forall j, `|L (ey j)| <= M) -> forall v, `|L v| <= M * \sum_j `|v j|.
Proof.
move=> hL v; rewrite gt_7_5_hom_coordinate_sum mulr_sumr.
apply: le_trans (ler_norm_sum _ _ _) _.
apply: ler_sum=> j _; rewrite normrM [M * _]mulrC.
by apply: ler_wpM2l; [exact: normr_ge0 | exact: hL].
Qed.

(** Source for [gt_7_5_class_one_lipschitz]: a class one function on R^k
    with bounded partial derivatives is Lipschitz, the estimate
    |f(u_m) - f(u)| <= sup|f'| |u_m - u| in the proof of Lemma 7.5,
    p. 151; Federer 3.1.1. *)
Lemma gt_7_5_class_one_lipschitz (f : Y -> R^o) (Df : Y -> Hom Y R^o)
    (M : R) :
  is_norm_class_one_field NY NS setT f Df -> 0 <= M ->
  (forall y j, `|Df y (ey j)| <= M) ->
  forall y z, `|f y - f z| <= M * k%:R * \sum_j `|y j - z j|.
Proof.
move=> hf hM hb y z.
have hConvex : is_inner_convex (setT : set Y) by [].
have hk : 0 <= M * k%:R by rewrite mulr_ge0.
have hBound a v : `|Df a v| <= M * k%:R * NY v.
  apply: le_trans (gt_7_5_hom_partials_bound (hb a) v) _.
  rewrite -mulrA; apply: ler_wpM2l; first exact: hM.
  apply: le_trans (ler_sum _ (fun j _ => gt_7_5_coordinate_le_norm v j)) _.
  by rewrite sumr_const card_ord mulr_natl.
have h := @norm_differential_convex_bound R Y R^o NY NS GY GS setT setT f
  (M * k%:R) hConvex hk.
apply: le_trans (h _ y z Logic.I Logic.I) _.
  move=> a _; exists (Df a); split; last exact: hBound.
  exact: (@norm_class_one_differential R Y R^o NY NS setT f Df hf a Logic.I).
apply: ler_wpM2l; first exact: hk.
apply: le_trans (gt_7_5_norm_le_coordinate_sum (y - z)) _.
by apply: ler_sum=> j _; rewrite !ffunE.
Qed.
End ChainRuleCoordinateBounds.

Section ChainRulePartialContinuity.
Variable R : realType.
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).

(** Source for [gt_7_5_partial_class_zero]: the partial derivatives of
    a class one function are continuous, “f in C^1” in Lemma 7.5,
    p. 151; Federer 3.1.1. *)
Lemma gt_7_5_partial_class_zero (V : lmodType R) (NV : V -> R)
    (hNV : is_real_norm NV) (A : set V) (f : V -> R^o) (Df : V -> Hom V R^o)
    (v : V) :
  is_norm_class_one_field NV NS A f Df ->
  norm_class_zero NV NS A (fun a => Df a v).
Proof.
move=> hf a ha; split; first exact: ((norm_class_one_zero hf) a ha).1.
move=> e he.
have hv : 0 <= NV v := real_seminorm_nonnegative hNV.1 v.
have hpos : 0 < NV v + 1 by lra.
have he' : 0 < e / (NV v + 1) by rewrite divr_gt0.
have [d [hd hb]] := norm_class_one_continuity hf ha he'.
exists d; split=> // h hA hh.
have hle := hb h hA hh v.
change (is_true (`|Df (a+h) v - Df a v| <= e / (NV v + 1) * NV v)) in hle.
apply: le_lt_trans hle _.
have hlt : e / (NV v + 1) * NV v < e / (NV v + 1) * (NV v + 1).
  by rewrite ltr_pM2l //; lra.
by rewrite divfK ?gt_eqF // in hlt.
Qed.
End ChainRulePartialContinuity.

Section ChainRuleLebesgueMeasurability.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).

(** Source for [gt_7_5_class_zero_measurable]: continuous functions on
    R^n are Lebesgue measurable on every subset, as used for the smooth
    approximants in the proof of Lemma 7.5, p. 151; Federer 2.3.2. *)
Lemma gt_7_5_class_zero_measurable (F : X -> R^o) (A : set T) :
  norm_class_zero NX NS setT F ->
  is_measure_measurable_function (measure_restrict Leb A)
    (partial_function_total (F : T -> real_line_metric R)).
Proof.
move=> hF.
have hm := measure_restrict_is_measure hLeb A.
apply: (total_scalar_real_measurable hm).
have hc : continuous (fun x : T => (F x : ST)).
  move=> x; apply: continuous_comp.
    exact: (@euclidean_distribution_inner_to_norm R n x).
  exact: (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT F x hF
    Logic.I).
apply: (measurable_function_for_restricted_measure hLeb).
rewrite /total_scalar_function; constructor.
- rewrite partial_function_total_domain.
  exact: measure_almost_everywhere_true hLeb.
- move=> W hW; rewrite partial_function_total_preimage.
  exact: (borel_regular_borel_measurable hLeb
    (@euclidean_lebesgue_borel_regular R n) (continuous_borel_function hc hW)).
Qed.
End ChainRuleLebesgueMeasurability.
