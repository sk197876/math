(** MK2, last paragraph of the proof of Theorem 9.25.
    The pointwise distance bound on the height cylinder
    and the cylinder mass bound give a radius-independent
    upper bound for the normalised height of the comparison graph. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureSubsetIntegral MeasureSubsetConstantIntegral MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureUpperIntegralMonotone MeasureUpperIntegralNonnegative
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialExtendedOrderLoci
  SummableRealFunctionUP EuclideanBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightUniformBound.
Variables (R : realType) (X : choiceType) (k Q : nat).
Variable mu : set X -> \bar R.
Variable D : set X.
Variable distance : X -> R.
Local Notation height_square := (real_total_integrand (fun z => (distance z)^+2)).
Local Notation height := (measure_subset_upper_integral mu D height_square).
Local Notation omega := (euclidean_unit_ball_volume R k).

Theorem mk2_9_25_uniform_comparison_height (s : R) :
  0 < s -> is_measure mu -> measure_measurable mu D ->
  (forall z, D z -> 0 <= distance z <= (17/16)*s) ->
  (mu D <= (2*Q%:R*omega*(4*s)^+k)%:E)%E ->
  height \is a fin_num /\
  Num.sqrt (fine height/s^+k.+2) <= (17/16)*Num.sqrt (2*Q%:R*omega*4^+k).
Proof.
move=> s0 measure_mu measured_D distance_bound mass_D.
pose A : R := 17/16.
pose M := 2*Q%:R*omega*4^+k.
pose f := partial_function_zero_extension 0%E D height_square.
pose g := partial_function_zero_extension 0%E D (partial_function_total (fun _ : X => ((A*s)^+2)%:E)).
have A0 : 0 <= A by rewrite /A divr_ge0 ?ler0n.
have M0 : 0 <= M by rewrite /M !mulr_ge0 ?ler0n ?exprn_ge0 ?ltW //; exact: (euclidean_unit_ball_volumeE R k).2.
have compare : measure_almost_everywhere mu (partial_extended_le_locus f g).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> z _.
  case: (pselect (D z))=> on_D.
  - exists ((distance z)^+2)%:E, ((A*s)^+2)%:E.
    split; first by apply/partial_function_zero_extension_graph; left; split=> //; exact/real_total_integrand_graph.
    split; first by apply/partial_function_zero_extension_graph; left.
    have /andP[d0 bound] := distance_bound z on_D.
    have nonnegative : 0 <= A*s := mulr_ge0 A0 (ltW s0).
    rewrite lee_fin.
    by apply: lerXn2r; rewrite ?nnegrE; [exact: d0|exact: nonnegative|exact: bound].
  - exists 0%E, 0%E; split; first by apply/partial_function_zero_extension_graph; right.
    by split; first by apply/partial_function_zero_extension_graph; right.
have nonnegative : (0 <= height)%E.
  apply: (@measure_upper_integral_nonnegative R X mu measure_mu f).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> z _.
  case: (pselect (D z))=> on_D.
  - exists ((distance z)^+2)%:E; split; last by rewrite lee_fin sqr_ge0.
    by apply/partial_function_zero_extension_graph; left; split=> //; exact/real_total_integrand_graph.
  - exists 0%E; split; last exact: lexx 0%E.
    by apply/partial_function_zero_extension_graph; right.
have upper_g : measure_upper_integral mu g = (((A*s)^+2)%:E * mu D)%E.
  apply: measure_upper_integral_unique (measure_upper_integral_specification mu g) _.
  exact: (@measure_nonnegative_constant_subset_integral R X mu D ((A*s)^+2)%:E
    measure_mu measured_D (ltac:(by rewrite lee_fin sqr_ge0))).2.1.
have height_mass := @measure_upper_integral_monotone R X mu measure_mu f g compare.
rewrite upper_g in height_mass.
have bound := le_trans height_mass
  (lee_wpmul2l (ltac:(by rewrite lee_fin sqr_ge0) : (0 <= ((A*s)^+2)%:E)%E) mass_D).
have mass_scale : (A*s)^+2*(2*Q%:R*omega*(4*s)^+k) = A^+2*M*s^+k.+2.
  have sp : s^+2*s^+k = s^+k.+2 by rewrite -exprD addnC addn2.
  rewrite /M !exprMn -sp.
  ring.
rewrite -EFinM mass_scale in bound.
have value_bound : (height <= (A^+2*M*s^+k.+2)%:E)%E := bound.
have finite : height \is a fin_num by rewrite ge0_fin_numE //; exact: le_lt_trans bound (ltry _).
split; first exact: finite.
have scaling : fine height/s^+k.+2 <= A^+2*M.
  rewrite ler_pdivrMr ?exprn_gt0 //.
  by move: value_bound; rewrite -(fineK finite) lee_fin.
have bound_nonnegative : 0 <= A^+2*M := mulr_ge0 (sqr_ge0 A) M0.
have sqrt_bound := (ltac:(by rewrite (@ler_sqrt R _ _ bound_nonnegative); exact: scaling) :
  Num.sqrt (fine height/s^+k.+2) <= Num.sqrt (A^+2*M)).
apply: le_trans sqrt_bound _.
by rewrite sqrtrM ?sqr_ge0 // sqrtr_sqr ger0_norm.
Qed.

End DecayHeightUniformBound.
