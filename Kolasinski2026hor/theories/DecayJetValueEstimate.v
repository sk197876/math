(** Kolasiński, Lemma 10.5, equation (diff-sup).
    Select a point below the mean square of the difference
    and use the first derivative estimate along the ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import RealNormUP MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureNonnegativeZero FiniteMeasureBoundedNorm
  AdmissibleDeformationRectifiableRestriction PartialFunctionBasic PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetValueEstimate.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (B : set X).
Local Notation nu := (measure_restrict mu B).
Variables (volume : R).

Local Lemma value_below_mean (f : X -> R) (a : R) :
  is_measure mu -> 0 < volume -> nu setT=volume%:E ->
  is_measure_integral nu (real_total_integrand f) a%:E ->
  exists x, B x /\ f x <= a/volume.
Proof.
move=> measure_mu volume0 area integral.
have measure_nu := measure_restrict_is_measure measure_mu B.
have constant := @finite_measure_constant_integral R X nu measure_nu volume (a/volume) area.
rewrite divfK ?gt_eqF // in constant.
have I_c : is_measure_integral nu (real_total_integrand (fun _ : X => a/volume)) a%:E.
  by apply: (measure_integral_graph_equivalent _ constant)=> x z; rewrite real_total_integrand_graph.
have error := @real_total_integral_subtract R X nu measure_nu _ _ _ _ integral I_c.
rewrite subrr in error.
apply: contrapT=> no_point.
have strict x : B x -> a/volume < f x.
  move=> Bx; rewrite ltNge; apply/negP=> h; apply: no_point.
  by exists x.
have on_B := @measure_restrict_almost_everywhere_set R X mu measure_mu B.
have nonnegative : measure_almost_everywhere nu
    (partial_extended_nonnegative_locus (real_total_integrand (fun x => f x-a/volume))).
  apply: (@measure_almost_everywhere_mono R X nu measure_nu _ _ _ on_B)=> x Bx.
  exists (f x-a/volume)%:E; split; first by rewrite real_total_integrand_graph.
  by rewrite lee_fin subr_ge0; exact: ltW (strict x Bx).
have zero := @nonnegative_integral_zero_almost_equal R X nu measure_nu _ error nonnegative.
have impossible : measure_almost_everywhere nu set0.
  apply: (@measure_almost_everywhere_mono R X nu measure_nu _ _ _
    (measure_almost_everywhere_and measure_nu on_B zero))=> x [Bx [z [value z0]]].
  change (0%E = z) in z0.
  have val := (real_total_integrand_graph (fun x => f x-a/volume) x z).1 value.
  have pos : 0 < f x-a/volume by rewrite subr_gt0; exact: strict x Bx.
  by move: pos; rewrite (EFin_inj (etrans val (esym z0))) ltxx.
have exchange : nu setT = 0%E by move: impossible; rewrite /measure_almost_everywhere setC0.
by move: volume0; rewrite (EFin_inj (etrans (esym area) exchange)) ltxx.
Qed.

Variables (Y : lmodType R) (N : Y -> R) (hN : is_real_norm N) (f : X -> Y).

Theorem mk2_10_5_value_bound_from_square_integral (a height oscillation : R) :
  is_measure mu -> 0 < volume -> nu setT=volume%:E -> 0 <= height ->
  is_measure_integral nu (real_total_integrand (fun x => (N (f x))^+2)) a%:E ->
  a <= height^+2*volume ->
  (forall x y, B x -> B y -> N (f x-f y) <= oscillation) ->
  forall x, B x -> N (f x) <= height+oscillation.
Proof.
move=> measure_mu volume0 area height0 square bound lipschitz x Bx.
have [y [By small]] := value_below_mean measure_mu volume0 area square.
have mean_bound : a/volume <= height^+2 by rewrite ler_pdivrMr.
have val : N (f y) <= height.
  have y0 := real_seminorm_nonnegative hN.1 (f y).
  by rewrite -(@ler_pXn2r R 2%N isT _ _ y0 height0); exact: le_trans small mean_bound.
have same : f x = f y+(f x-f y) by rewrite addrC subrK.
rewrite {1}same; apply: le_trans (real_seminorm_triangle hN.1 _ _) _.
exact: lerD val (lipschitz x y Bx By).
Qed.

End DecayJetValueEstimate.
