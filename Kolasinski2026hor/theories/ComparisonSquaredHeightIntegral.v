(** Kolasiński, Lemmas 9.21 and 10.13(1). On a finite measurable
    cut a bounded Lipschitz vertical height has a finite square
    integral. The height need only be Lipschitz on the cut. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import CoveringFamilyUP MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral RestrictedIntegralIdentity RestrictedAlmostEverywhere TopologicalBorel
  TotalScalarLpUP SummableRealFunctionUP FiniteMeasureEssentialBoundIntegrable.
From Menne2012 Require Import HeightMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSquaredHeightIntegral.
Variables (R : realType) (X : metricType R) (mu : set X -> \bar R) (S : set X).
Variables (d : X -> R) (L M : R).
Local Notation nu := (measure_restrict mu S).
Local Notation square := (fun x => (d x)^+2).

Theorem mk2_comparison_squared_height_subset_integral :
  is_measure mu -> (forall B, borel_set B -> measure_measurable mu B) -> measure_measurable mu S ->
  (mu S < +oo)%E -> 0 <= L -> 0 <= M ->
  (forall x, S x -> 0 <= d x <= M) -> (forall x y, S x -> S y -> `|d x-d y| <= L*mdist x y) ->
  exists w : R, is_measure_subset_integral mu S (real_total_integrand square) w%:E.
Proof.
move=> measure_mu borel_mu measured_S finite_S L0 M0 bounded lip.
have measure_nu := measure_restrict_is_measure measure_mu S.
have finite_nu : (nu setT < +oo)%E by rewrite /measure_restrict setIT.
have square_lip x y : S x -> S y -> `|square x-square y| <= (2*M*L)*mdist x y.
  move=> Sx Sy.
  have /andP[x0 xM] := bounded x Sx.
  have /andP[y0 yM] := bounded y Sy.
  have split_square : (d x)^+2-(d y)^+2 = (d x+d y)*(d x-d y) by ring.
  rewrite split_square normrM (ger0_norm (addr_ge0 x0 y0)).
  have first := ler_wpM2r (normr_ge0 (d x-d y)) (lerD xM yM).
  have second := ler_wpM2l (addr_ge0 M0 M0) (lip x y Sx Sy).
  have group : (M+M)*(L*mdist x y) = (2*M*L)*mdist x y by ring.
  by rewrite -group; exact: le_trans first second.
have square0 : 0 <= 2*M*L by rewrite !mulr_ge0 ?ler0n.
have measurable := @menne_height_restricted_lipschitz_measurable R X mu S square _
  measure_mu borel_mu square0 square_lip.
have square_bound : measure_almost_everywhere nu [set x : X | (`|square x| <= M^+2)%R].
  apply: (@restricted_almost_everywhere_iff R X mu S _).2.
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ (measure_almost_everywhere_true measure_mu)).
  move=> x _ Sx; have /andP[x0 xM] := bounded x Sx.
  rewrite /mkset (ger0_norm (sqr_ge0 (d x))).
  exact: (@lerXn2r R 2 _ _ x0 M0 xM).
have [w I_w] := @finite_measure_essentially_bounded_summable R X nu square (M^+2)
  measure_nu finite_nu (sqr_ge0 M) measurable square_bound.
exists w.
exact: (@restricted_integral_zero_extension_iff R X mu measure_mu S _ _ measured_S).1 I_w.
Qed.

End ComparisonSquaredHeightIntegral.
