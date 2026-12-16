(** MK2, Lemma 6.11, p. 18. The density of the Laplace
    operator agrees with the volume load in the signed
    weak equation produced by Menne (2012), 7.6. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP Hom EuclideanDistributionMeasureContext Distributions SmoothCompactSet SmoothFunctionSupport SmoothTestSpaces
  CurrentMapDifferential EllipticSystemForms MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral RestrictedIntegralIdentity
  SummableRealFunctionUP SummableRealArithmetic.
From MK2 Require Import EllipticDensityUniqueness Ellipticity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletLaplaceTransfer.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm0 := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hm0 U).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation hS := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Sub f a := (is_measure_subset_integral Leb U (real_total_integrand f) a%:E).
Local Notation D phi := (@current_map_differential R m k U phi).

Lemma mk2_6_11_elliptic_system_test_of_distribution_test (phi : DT) :
  is_elliptic_system_test U (tv phi).
Proof.
have [K hSupp] := smooth_test_support_bound hS phi.
pose C := smooth_compact_carrier K.
have hC := smooth_compact_in_domain K.
have hOff : forall x, ~ C x -> tv phi x=0.
  exact: (smooth_function_compact_support_iff hS K (smooth_test_inclusion hS phi)).1 hSupp.
have hCompact := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) (smooth_compact_is_compact K).
change (@compact E ((fun x : X => (x : E)) @` C)) in hCompact.
rewrite image_id in hCompact.
split; first exact: smooth_test_value_smooth.
by exists C; split=> //; split.
Qed.

Theorem mk2_6_11_laplace_density_eq (F : X -> H) (f g : X -> Y) :
  (forall phi, is_elliptic_system_test U phi -> exists s : R,
    Int (fun x => dotH (F x) (D phi x)) s /\ Int (fun x => -dotY (f x) (phi x)) s) ->
  (forall phi, is_elliptic_system_test U phi -> exists t : R,
    is_elliptic_energy U (fun _ => b0) (D phi) F (-t) /\ Sub (fun x => dotY (phi x) (g x)) t) ->
  measure_almost_everywhere mu [set x : E | f x=g x].
Proof.
move=> hF hG.
have hC h a := @restricted_integral_zero_extension_iff R E Leb hm0 U (real_total_integrand h) a%:E hUM.
have hPair (phi : DT) : exists t : R,
  Sub (fun x => dotY (tv phi x) (f x)) t /\ Sub (fun x => dotY (tv phi x) (g x)) t.
  have hTest := mk2_6_11_elliptic_system_test_of_distribution_test phi.
  have [s [hs hs0]] := @hF _ hTest.
  have [t [ht ht0]] := @hG _ hTest.
  have hE : Sub (fun x => dotH (F x) (D (tv phi) x)) (-t).
    rewrite /is_elliptic_energy in ht.
    have e : (fun x : E => elliptic_form_value b0 (D (tv phi) x) (F x)) = fun x => dotH (F x) (D (tv phi) x).
      by apply: funext=> x; rewrite mk2_6_5_laplacian_form_value (inner_symmetric hH).
    by rewrite e in ht.
  have eST : s= -t := EFin_inj (measure_integral_unique hs ((hC _ _).2 hE)).
  exists t; split=> //.
  have h := @real_total_integral_scale R E mu hm _ _ (-1) hs0.
  rewrite eST mulN1r opprK in h.
  have eQ : (fun x : E => -1 * -dotY (f x) (tv phi x)) = fun x => dotY (tv phi x) (f x).
    by apply: funext=> x; rewrite mulN1r opprK (inner_symmetric hY).
  rewrite eQ in h; exact: (hC _ _).1 h.
have [j hj] := choice hPair.
exact: (@mk2_6_4_distribution_density_unique R m k U hU f g j (fun phi => (hj phi).1) (fun phi => (hj phi).2)).
Qed.
End DirichletLaplaceTransfer.
