(** Kolasiński, Lemma 9.23. Restricting the distribution to a
    smaller open set cannot increase the negative norm. Extend
    each admissible test by zero, with its differential on the
    smaller set and the zero differential elsewhere. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom Distributions SmoothTestSpaces
  ContinuousMultilinearSealed FiniteCoordinates
  SmoothFunctionSupport SmoothLocalSupport TestZeroExtensionUP TestZeroExtensionSealed
  TestZeroExtensionLaws TestZeroExtensionDerivatives
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RestrictedAlmostEverywhere TotalEssentialNormBound RegularityStatement SobolevHilbertDifferential.
From MK2 Require Import NegativeNorms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayNegativeNormRestriction.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation T := (inner_metric_space (IP m)).
Local Notation NX := (inner_norm (IP m)).
Local Notation NY := (inner_norm (IP k)).
Local Notation GX := (inner_norm_real_norm (IP m)).
Local Notation GY := (inner_norm_real_norm (IP k)).
Variables U V : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x) (inside : U `<=` V).
Local Notation E W hW := (@distribution_smooth_space R X Y NX NY GX GY W hW).
Local Notation value W hW := (@distribution_smooth_value R X Y NX NY GX GY W hW).
Local Notation laws W hW := (@distribution_smooth_laws R X Y NX NY GX GY W hW).
Local Notation test W hW := (@distribution_test_space R X Y NX NY GX GY W hW).
Local Notation test_value W hW := (@distribution_test_value R X Y NX NY GX GY W hW).
Local Notation dist W hW := (@distribution_space R X Y NX NY GX GY W hW).
Local Notation D W hW := (@distribution_smooth_derivatives R X Y NX NY GX GY W hW).
Local Notation derivative_laws W hW := (@distribution_smooth_derivative_laws R X Y NX NY GX GY W hW).
Local Notation ext := (@TestZeroExtension.operator R X Y NX NY GX GY U V hV inside _ _ _ _ (laws U hU) (laws V hV)).
Local Notation ext_laws := (@TestZeroExtension.laws R X Y NX NY GX GY U V hV inside _ _ _ _ (laws U hU) (laws V hV)).
Local Notation neg W hW := (@mk2_6_6_negative_norm R m k W hW 0 +oo).
Local Notation unit W hW := (@mk2_6_6_test_norm R m k W hW 0 +oo).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Definition mk2_9_23_restrict_distribution : Hom (dist V hV) (dist U hU) :=
  @distribution_open_restriction R X Y NX NY GX GY U V hU hV inside
    _ _ _ _ (laws U hU) (laws V hV) _ _ (derivative_laws U hU) (derivative_laws V hV).

Local Notation jet W hW g x := (D W hW 1%N x (smooth_test_inclusion (laws W hW) g)).

Lemma mk2_9_23_extended_test_jet (f : test U hU) x :
  (U x -> jet V hV (ext f) x = jet U hU f x) /\
  (V x -> ~ U x -> jet V hV (ext f) x = 0).
Proof.
split.
- move=> Ux; symmetry.
  exact: (@test_zero_extension_higher_derivative R X Y NX NY GX GY U V hU inside
    _ _ _ _ (laws U hU) (laws V hV) _ _ (derivative_laws U hU) (derivative_laws V hV)
    ext ext_laws 1%N f x Ux).
move=> Vx not_U.
have off : ~ @smooth_function_support R X Y NX GX V (test V hV) (test_value V hV) (ext f) x.
  rewrite (@test_zero_extension_support R X Y NX NY GX GY U V inside _ _ _ _ (laws U hU) (laws V hV)
    ext ext_laws f).
  by move=> [Ux _]; apply: not_U.
have outside := @smooth_derivative_outside_support R X Y NX NY GX GY V hV
  (E V hV) (value V hV) (D V hV) (derivative_laws V hV)
  (smooth_test_inclusion (laws V hV) (ext f)) x Vx off 1%N.
exact outside.
Qed.

Lemma mk2_9_23_extend_unit_test (f : test U hU) :
  (unit U hU f <= 1)%E -> (unit V hV (ext f) <= 1)%E.
Proof.
move=> admissible.
have measure_Leb := @euclidean_lebesgue_is_measure R m.
have measure_V := measure_restrict_is_measure measure_Leb (V : set T).
rewrite /mk2_6_6_test_norm.
apply: (@total_essential_norm_bound R T (measure_restrict Leb V) measure_V _ 1 ler01).
apply: (@restricted_almost_everywhere_iff R T Leb V _).2.
apply: (@measure_almost_everywhere_mono R T Leb measure_Leb _ _ _ (measure_almost_everywhere_true measure_Leb)).
move=> x _ Vx.
have [equal zero] := mk2_9_23_extended_test_jet f x.
change (`|regularity_jet_length (jet V hV (ext f) x)| <= 1).
have length0 : 0 <= regularity_jet_length (jet V hV (ext f) x) := sqrtr_ge0 _.
rewrite (ger0_norm length0).
case: (pselect (U x))=> Ux.
- rewrite (equal Ux).
  have gradient := @mk2_6_6_unit_test_gradient R m k U hU f admissible x Ux.
  have length := @mk2_6_6_test_gradient_length R m k U hU f x Ux.
  exact (eq_ind_r (fun a : R => is_true (a <= 1)) gradient length).
rewrite (zero Vx Ux) /regularity_jet_length /sobolev_hilbert_differential_length.
have total : (\sum_(s : {ffun 'I_1 -> 'I_m})
  (inner_norm (IP k) (@ContinuousMultilinear.evaluation R 1 X Y NX NY GX GY
    [ffun j => @coordinate_basis R m (s j)] 0))^+2) = 0.
  by apply: big1=> s _; rewrite linear0 inner_norm0 expr0n.
by rewrite total mulr0 sqrtr0.
Qed.

Theorem mk2_9_23_negative_norm_restriction (S : dist V hV) :
  (neg U hU (mk2_9_23_restrict_distribution S) <= neg V hV S)%E.
Proof.
apply/ereal_supP=> _ [f admissible <-].
have eval := @distribution_open_restriction_evaluation R X Y NX NY GX GY U V hU hV inside
  _ _ _ _ (laws U hU) (laws V hV) _ _ (derivative_laws U hU) (derivative_laws V hV) S f.
change (@distribution_value R X Y NX NY GX GY U hU (mk2_9_23_restrict_distribution S) f =
  @distribution_value R X Y NX NY GX GY V hV S (ext f)) in eval.
rewrite eval.
apply: ereal_sup_ubound.
by exists (ext f); first exact: mk2_9_23_extend_unit_test admissible.
Qed.

End DecayNegativeNormRestriction.
