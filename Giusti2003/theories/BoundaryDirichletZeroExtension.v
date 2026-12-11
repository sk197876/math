(** Giusti (2003), section 10.2, Propositions 10.2 and 10.3.
    The zero-trace comparison on the smaller domain comes with
    a zero extension of its value and gradient to the larger
    domain. The compact tests and their moment limits also extend. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP NormRegularity
  NormDifferentialLocal NormClassOneUP NormRegularityOperations Hom CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  FiniteBorelProductRestriction SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP
  ExtendedRealOrderLimit EllipticSystemForms EllipticTestExtension RestrictedTotalLone TotalScalarCutoff.
From Giusti2003 Require Import BoundaryZeroExtendedField.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryDirichletZeroExtension.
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
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (U V : set E).
Hypotheses (hUV : U `<=` V) (hUM : measure_measurable Leb U)
  (hV : forall x, V x -> norm_domain_interior NX V x).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation cut := (@giusti_10_1_zero_field R E _ U).
Local Notation D f := (@current_map_differential R m k setT f).

Lemma giusti_10_32_test_in_larger_domain (theta : X -> Y) :
  is_elliptic_system_test U theta -> is_elliptic_system_test V theta.
Proof.
move=> hTheta.
have [hWhole _] := @elliptic_test_whole_extension R m k U theta hTheta.
split.
- move=> l.
  exact: (@norm_class_open_restriction R X Y NX NY GX GY setT V theta l
    (fun _ _ => Logic.I) hV (hWhole l)).
have [K [hK [hKU hOff]]] := hTheta.2.
by exists K; split=> //; split; first exact: subset_trans hKU hUV.
Qed.

Lemma giusti_10_32_zero_extension_signed_integral (f : E -> R) b :
  I U f b -> I V (total_scalar_cutoff U f) b.
Proof.
have e := @measure_restrict_nested_subset R E Leb V U hUV.
rewrite -e.
exact: (@restricted_real_integral_cutoff_iff R E (mu V) (hm V) U f b%:E
  (@measure_restrict_measurable R E Leb V U hUM)).1.
Qed.

Lemma giusti_10_32_zero_extension_value (u : X -> Y) a : MY U u a -> MY V (cut u) a.
Proof.
have e := @measure_restrict_nested_subset R E Leb V U hUV.
move=> h; rewrite -e in h.
exact: (@giusti_10_1_zero_field_square_moment R E Y _ hY (mu V) (hm V) U
  (@measure_restrict_measurable R E Leb V U hUM) u a h.1 h.2).
Qed.

Lemma giusti_10_32_zero_extension_gradient (F : X -> H) b : MH U F b -> MH V (cut F) b.
Proof.
have e := @measure_restrict_nested_subset R E Leb V U hUV.
move=> h; rewrite -e in h.
exact: (@giusti_10_1_zero_field_square_moment R E H _ hH (mu V) (hm V) U
  (@measure_restrict_measurable R E Leb V U hUM) F b h.1 h.2).
Qed.

Theorem giusti_10_32_extend_dirichlet_test_errors (theta : X -> Y) (u : X -> Y) (F : X -> H) a b :
  is_elliptic_system_test U theta ->
  MY U (fun x => theta x-u x) a -> MH U (fun x => D theta x-F x) b ->
  MY V (fun x => theta x-cut u x) a /\ MH V (fun x => D theta x-cut F x) b.
Proof.
move=> hT hA hB.
have eT : cut theta=theta.
  have [K [_ [hKU hOff]]] := hT.2.
  apply: funext=> x; case: (pselect (U x))=> hx; first exact: giusti_10_1_zero_field_on.
  rewrite giusti_10_1_zero_field_off //; symmetry.
  exact: (hOff x (fun h => hx (@hKU x h))).
have eD : cut (D theta)=D theta.
  have hD := (@elliptic_test_restricted_gradient R m k U theta hT).2.
  apply: funext=> x; case: (pselect (U x))=> hx; first exact: giusti_10_1_zero_field_on.
  by rewrite giusti_10_1_zero_field_off // hD.
have hA0 := giusti_10_32_zero_extension_value hA.
have hB0 := giusti_10_32_zero_extension_gradient hB.
by rewrite giusti_10_1_zero_field_difference eT in hA0; rewrite giusti_10_1_zero_field_difference eD in hB0.
Qed.
End BoundaryDirichletZeroExtension.
