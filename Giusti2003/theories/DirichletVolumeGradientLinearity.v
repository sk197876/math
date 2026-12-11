(** Giusti (2003), section 10.4, equation (10.61). The quadratic
    Dirichlet gradients respect linear combinations of volume loads.
    Test each equation with the smooth approximants of each solution
    and pass to the limit before combining the resulting integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerProductUP Bilinear Hom CurrentMapDifferential
  RealNormUP NormMetric SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticInnerTwoForm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureNonnegativeZero MeasureAlmostUP MeasureAlmostBasic EllipticFiniteTestIntegrals
  PartialExtendedOrderLoci RealTotalCharacteristicBounds SummableRealFunctionUP SummableRealArithmetic LatticeL1ApproximationLaws
  ExtendedRealOrderLimit PartialFunctionBasic MeasurableFunctionUP ClassOneWeakHarmonic
  RealMetricBackground BorelFunctionUP BorelFunctionBasic EllipticSymbolOperator.
From Giusti2003 Require Import BoundaryVolumeWeakTestPassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVolumeGradientLinearity.
Variables (R : realType) (m k : nat) (J : finType).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Variable U : set E.
Local Notation mu := (measure_restrict (@euclidean_lebesgue_measure R m) U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M V f := (is_measure_measurable_function mu (partial_function_total (f : E -> V))).
Local Notation SQ V f := (fun x => (V (f x))^+2).
Local Notation d phi := (@current_map_differential R m k U phi).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Theorem giusti_10_61_volume_gradient_zero_combination
    (u g : J -> X -> Y) (F : J -> X -> H) (theta : J -> nat -> X -> Y)
    (a b c : J -> R) (a_j b_j : J -> nat -> R) (lambda : J -> R) :
  (forall i, M YT (u i) /\ I (SQ NY (u i)) (a i)) ->
  (forall i, M HT (F i) /\ I (SQ NH (F i)) (b i)) ->
  (forall i, M YT (g i) /\ I (SQ NY (g i)) (c i)) ->
  (forall i phi, is_elliptic_system_test U phi -> exists s : R,
    I (fun x => dotH (F i x) (d phi x)) s /\ I (fun x => dotY (g i x) (phi x)) s) ->
  (forall i j, is_elliptic_system_test U (theta i j)) ->
  (forall i j, M YT (fun x => theta i j x-u i x) /\ I (SQ NY (fun x => theta i j x-u i x)) (a_j i j)) ->
  (forall i j, M HT (fun x => d (theta i j) x-F i x) /\ I (SQ NH (fun x => d (theta i j) x-F i x)) (b_j i j)) ->
  (forall i, Lim (a_j i) /\ Lim (b_j i)) ->
  (forall x, \sum_i lambda i *: g i x = 0) ->
  measure_almost_everywhere mu [set x : E | \sum_i lambda i *: F i x = 0].
Proof.
move=> hu hF hg hWeak hSmooth hUA hFA hL hZero.
have [A [hA hOp]] := @elliptic_inner_two_form_exists R H dotH hH.
have hAB p q : is_borel_function (fun _ : E => (elliptic_form_value A p q : real_line_metric R)).
  apply: continuous_borel_function.
  exact: cst_continuous.
have hPair i j : exists z, I (fun x => dotH (F i x) (F j x)) z /\ I (fun x => dotY (g i x) (u j x)) z.
  have h := @giusti_10_3_volume_test_passage R m k U (fun _ => A) (F i) (g i) hAB 1 ltr01 (fun _ => hOp)
    (u j) (F j) (theta j) (fun l => d (theta j l)) (b i) (c i) (a j) (b j) (a_j j) (b_j j)
    (hF i).1 (hF i).2 (hg i).1 (hg i).2 (hu j).1 (hu j).2 (hF j).1 (hF j).2
    (hUA j) (hFA j) (hL j).1 (hL j).2.
  have hTest l : exists s, I (fun x => dotY (g i x) (theta j l x)) s /\
      I (fun x => elliptic_form_value A (F i x) (d (theta j l) x)) s.
    have [s [hs hs0]] := @hWeak i (theta j l) (hSmooth j l).
    exists s; split; first exact hs0.
    by under eq_fun do rewrite hA; exact hs.
  have [s [hs hs0]] := h hTest.
  exists s; split; last exact hs.
  have e : (fun x => elliptic_form_value A (F i x) (F j x)) = (fun x => dotH (F i x) (F j x)).
    by apply: funext=> x; rewrite hA.
  by rewrite e in hs0.
have hP (v : [the finType of (J * J)%type]) := hPair v.1 v.2.
have [z hz] := choice hP.
pose F0 x := \sum_i lambda i *: F i x.
have hTerm j : I (fun x => dotH (F0 x) (F j x)) 0.
  pose t := \sum_i lambda i*z (i,j).
  have h1 := @elliptic_finite_test_integrals_sum R E mu hm J
    (fun i x => lambda i*dotH (F i x) (F j x)) (fun i => lambda i*z (i,j))
    (fun i => @real_total_integral_scale R E mu hm _ _ (lambda i) (hz (i,j)).1).
  have h2 := @elliptic_finite_test_integrals_sum R E mu hm J
    (fun i x => lambda i*dotY (g i x) (u j x)) (fun i => lambda i*z (i,j))
    (fun i => @real_total_integral_scale R E mu hm _ _ (lambda i) (hz (i,j)).2).
  have e0 : (fun x => \sum_i lambda i*dotY (g i x) (u j x)) = fun _ => 0.
    apply: funext=> x.
    have h := congr1 (fun v => dotY v (u j x)) (hZero x).
    rewrite (bil0l (inner_bilinear hY)) (bilinear_suml (inner_bilinear hY)) in h.
    by move: h; under eq_bigr do rewrite (bilZl (inner_bilinear hY)).
  rewrite e0 in h2.
  have eC : t=0 := EFin_inj (measure_integral_unique h2 (real_total_zero_integral hm)).
  have e1 : (fun x => \sum_i lambda i*dotH (F i x) (F j x)) = fun x => dotH (F0 x) (F j x).
    apply: funext=> x; rewrite /F0 (bilinear_suml (inner_bilinear hH)).
    by apply: eq_bigr=> i _; rewrite (bilZl (inner_bilinear hH)).
  rewrite /t in eC.
  by rewrite e1 eC in h1.
have hEss := @elliptic_finite_test_integrals_sum R E mu hm J
  (fun j x => lambda j*dotH (F0 x) (F j x)) (fun _ => 0)
  (fun j => ltac:(have h := @real_total_integral_scale R E mu hm _ _ (lambda j) (hTerm j);
    by rewrite mulr0 in h)).
have e : (fun x => \sum_j lambda j*dotH (F0 x) (F j x)) = SQ NH F0.
  apply: funext=> x; rewrite inner_norm_sqr {2}/F0 (bilinear_sumr (inner_bilinear hH)).
  by apply: eq_bigr=> j _; rewrite (bilZr (inner_bilinear hH)).
rewrite e big1 // in hEss.
have h0 : measure_almost_everywhere mu (partial_extended_nonnegative_locus (real_total_integrand (SQ NH F0))).
  apply: (@measure_almost_everywhere_mono R E mu hm setT _ _ (measure_almost_everywhere_true hm))=> x _.
  exists ((NH (F0 x))^+2)%:E; split; first by rewrite real_total_integrand_graph.
  by rewrite lee_fin sqr_ge0.
have hAe := @nonnegative_integral_zero_almost_equal R E mu hm _ hEss h0.
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAe)=> x [z0 [hz0 hz1]].
move: hz0 hz1; rewrite real_total_integrand_graph=> <- hz1.
change (0%E = ((NH (F0 x))^+2)%:E) in hz1.
have eN := EFin_inj (esym hz1).
move/eqP: eN; rewrite expf_eq0 // inner_norm_eq0.
exact/eqP.
Qed.
End DirichletVolumeGradientLinearity.
