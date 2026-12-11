(** Giusti (2003), section 10.3, the application of Lemma 7.3
    to centred gradient and Hessian moments in Theorems 10.12
    and 10.13. Measure inclusion and minimisation by the mean
    give the monotonicity needed between consecutive scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerNorm InnerMetric Hom EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction FiniteBorelProductRestriction RestrictedFunctionMeasurability MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP.
From Giusti2003 Require Import BoundaryHalfCube BoundarySquareRestriction BoundaryGradientMeanComparison
  DirichletGradientAssembly.
From Giusti2003 Require Import BoundaryHessianCentredComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCampanatoMeanMonotonicity.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation mass s := (s*(2*s)^+n).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu s := (measure_restrict Leb (Q s)).
Local Notation hm s := (measure_restrict_is_measure hLeb (Q s)).
Local Notation I s f b := (is_measure_integral (mu s) (real_total_integrand f) b%:E).
Local Notation M s f := (is_measure_measurable_function (mu s) (partial_function_total (f : E -> HT))).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation sq f := (fun x => (NH (f x))^+2).
Variable F : E -> H.

(** Source for [giusti_10_13_half_cube_centred_moment]: the integral
    of the squared deviation from the mean, used in (10.45) and
    the boundary form of (10.54). *)
Definition giusti_10_13_half_cube_centred_moment s b :=
  exists avg : 'I_m -> 'I_k -> R,
    (forall i j, I s (fun x => F x (e i) j) (avg i j*mass s)) /\
    I s (sq (fun x => F x-build avg)) b.
Local Notation Cm := giusti_10_13_half_cube_centred_moment.

(** Source for [giusti_10_13_half_cube_centred_moment_unique]:
    identify the actual function of radius to which Giusti applies
    Lemma 7.3, with no arbitrary choice of the mean. *)
Lemma giusti_10_13_half_cube_centred_moment_unique s a b :
  0 < s -> Cm s a -> Cm s b -> a = b.
Proof.
move=> hs [p [hp hP]] [q [hq hQ]].
have hMass : 0 < mass s := mulr_gt0 hs (exprn_gt0 n (mulr_gt0 (ltr0n R 2) hs)).
have hEq : p = q.
  apply: funext=> i; apply: funext=> j.
  have hi := EFin_inj (measure_integral_unique (hp i j) (hq i j)).
  have hm0 : mass s != 0 by rewrite gt_eqF.
  exact: (mulIf hm0 hi).
rewrite hEq in hP.
exact: EFin_inj (measure_integral_unique hP hQ).
Qed.

(** Source for [giusti_10_13_half_cube_centred_moment_monotone]:
    comparison of the smaller mean with the restriction of the
    larger mean, as used for the centred version of Lemma 7.3. *)
Theorem giusti_10_13_half_cube_centred_moment_monotone r t b :
  0 < t -> t <= r -> M r F -> Cm r b ->
  exists d, Cm t d /\ d <= b.
Proof.
move=> ht htr hF [p [hp hP]].
have hSub := @giusti_10_7_half_cube_nested R n t r htr.
have [hUM hVol] := @giusti_10_7_half_cube_volume R n t ht.
have hmT : mu t setT = (mass t)%:E by rewrite /measure_restrict setIT hVol.
have hMass : 0 < mass t := mulr_gt0 ht (exprn_gt0 n (mulr_gt0 (ltr0n R 2) ht)).
have hF0 := @measurable_function_for_restricted_measure R E HT (mu r) (hm r) (Q t) _ hF.
rewrite (@measure_restrict_nested_subset R E Leb (Q r) (Q t) hSub) in hF0.
have hG := @giusti_10_39_shifted_column_measurable R E m k (mu r) (hm r) F (build p) hF.
have [_ [b0 [hB0 hb0]]] := @giusti_10_3_square_moment_restrict R E H dot hH Leb hLeb (Q r) (Q t)
  hSub hUM (fun x => F x-build p) b hG hP.
have [q [d [hq [hd hd0]]]] := @giusti_10_27_gradient_mean_comparison R m k E (mu t) (hm t)
  F (mass t) b0 (build p) hMass hmT hF0 hB0.
by exists d; split; [exists q | exact: le_trans hd0 hb0].
Qed.
End BoundaryCampanatoMeanMonotonicity.
