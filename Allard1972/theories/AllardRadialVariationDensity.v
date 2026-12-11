(** Allard (1972), proof of 5.1(1), pp. 444–445.
    The variation moment on B(0,t) is the integral
    of x · eta(x) against the total first variation.
    Its positive and negative parts separately define
    Radon measures before taking their radial images. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormedTopology InnerNormInequalities InnerProductUP InnerProductLaws CoordinateProjection FiniteCoordinates
  MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact RealMetricBackground
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages PartialFunctionPostcomposition
  MeasurableGraphEquivalence MeasurableEuclideanCoordinates MeasureStepIntegralIdentification
  ExtendedRealOrderTopology NonnegativeExtendedScalarNorm TotalScalarMeasurability
  FiniteInnerPairingMeasurable MeasurableFiniteRealParts SummableRealFunctionUP
  RadonMeasureUP RadonBorelRegularity ContinuousRadonDensity CountableRadonDensity
  BorelRegularMeasureUP NonnegativeDensitySetUpperBound RealFiniteDensityIntegral MeasureDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialVariationDensity.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation S := (real_line_metric R).
Local Notation N := (inner_norm P).
Variable eta : E -> E.

Definition allard_radial_variation_moment (x : X) : R := B x (eta x).

Local Notation moment := allard_radial_variation_moment.
Local Notation positive := (fun x : X => Num.max (moment x) 0).
Local Notation negative := (fun x : X => Num.max (-moment x) 0).

Lemma allard_radial_variation_moment_parts x : positive x - negative x = moment x.
Proof.
case: (lerP 0 (moment x))=> sign.
- have nonpositive : -moment x <= 0 by rewrite oppr_le0.
  by rewrite (max_l sign) (max_r nonpositive) subr0.
- have nonnegative : 0 <= -moment x by rewrite oppr_ge0; exact: ltW sign.
  by rewrite (max_r (ltW sign)) (max_l nonnegative) sub0r opprK.
Qed.

Theorem allard_radial_variation_moment_bound :
  (forall x, N (eta x) <= 1) -> forall x, `|moment x| <= N x.
Proof.
move=> bounded x.
have h := inner_cauchy P x (eta x).
apply: le_trans h _.
have hmul := ler_wpM2l (inner_norm_nonnegative P x) (bounded x).
by rewrite mulr1 in hmul.
Qed.

Section MeasuredMoment.
Variable mu : set X -> \bar R.
Hypotheses (measure_mu : is_measure mu) (radon_mu : is_radon_measure mu).
Hypothesis measurable_eta : forall v, is_measure_measurable_function mu
  (real_total_integrand (fun x : X => B v (eta x))).

Theorem allard_radial_variation_moment_measurable :
  is_measure_measurable_function mu (partial_function_total (moment : X -> S)).
Proof.
have eta_domain : measure_almost_everywhere mu (partial_function_domain
    (partial_function_total (eta : X -> X))).
  by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true.
have eta_measurable : is_measure_measurable_function mu (partial_function_total (eta : X -> X)).
  apply: (measurable_euclidean_coordinate_criterion measure_mu eta_domain).2=> i.
  pose f x := B (@coordinate_basis R n i) (eta x).
  have extended_f : is_measure_measurable_function mu
      (partial_function_total (fun x => ((f x)%:E : extended_real_line R))).
    apply: (measurable_function_graph_equivalent _ (measurable_eta (@coordinate_basis R n i)))=> x y.
    by rewrite real_total_integrand_graph.
  have f_measurable := total_scalar_real_measurable measure_mu
    (@measurable_extended_finite_scalar R X mu measure_mu
      (fun x => (f x)%:E) extended_f).
  apply: (measurable_function_graph_equivalent _ f_measurable)=> x y.
  change (f x = y <-> exists v : X, eta x = v /\ v i = y).
  have pair_eq : B (@coordinate_basis R n i) (eta x) = eta x i.
    by rewrite (inner_symmetric P) euclidean_inner_basis.
  split.
  - move=> h; exists (eta x); split; first by [].
    by rewrite -pair_eq.
  - by move=> [v [<- <-]]; rewrite /f pair_eq.
have id_measurable : is_measure_measurable_function mu (partial_function_total (@id X)).
  constructor.
  - by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true.
  - move=> O open_O; rewrite partial_function_total_preimage.
    exact: (@radon_open_measurable R X mu radon_mu O open_O).
exact: (@finite_inner_total_pairing_measurable R X E B P n (@coordinate_basis R n)
  (@coordinate_basisP R n) mu measure_mu id eta id_measurable eta_measurable).
Qed.

Theorem allard_radial_variation_density_radon :
  (forall x, N (eta x) <= 1) ->
  is_radon_measure (measure_with_density mu (real_total_integrand positive)) /\
  is_radon_measure (measure_with_density mu (real_total_integrand negative)).
Proof.
move=> bounded.
have [positive_measurable negative_measurable] :=
  measurable_finite_real_parts measure_mu allard_radial_variation_moment_measurable.
have density_radon (w : X -> R) :
    is_measure_measurable_function mu (partial_function_total (w : X -> S)) ->
    (forall x, 0 <= w x <= N x) ->
    is_radon_measure (measure_with_density mu (real_total_integrand w)).
  move=> measurable_w bounds_w.
  pose H := real_total_integrand w.
  pose nu := measure_with_density mu H.
  pose C (j : nat) := @metric_closed_ball R X 0 j%:R.
  pose O (j : nat) := @metric_open_ball R X 0 j%:R.
  have open_O j : open (O j) := @metric_open_ball_open R X 0 j%:R.
  have sub_OC j : O j `<=` C j by move=> x hx; exact: ltW hx.
  have cover_O : setT `<=` \bigcup_j O j.
    move=> x _; exists (Num.bound (mdist (0 : X) x))=> //.
    exact: archi_boundP (mdist_ge0 (0 : X) x).
  have cover_C : setT `<=` \bigcup_j C j.
    by move=> x /cover_O [j _ hj]; exists j=> //; exact: sub_OC hj.
  have C_compact j : compact (C j) := @euclidean_closed_metric_ball_compact R n 0 j%:R.
  have compact_finite (K : set X) : compact K -> (nu K < +oo)%E.
    move=> compact_K.
    have compact_N : compact (N @` K : set R^o).
      exact: continuous_compact (continuous_subspaceT (@norm_continuous R X)) compact_K.
    have [b hb] := @filter_ex _ _ proper_pinfty_nbhs _ (compact_bounded compact_N).
    pose bound := `|b| + 1.
    have bound_pos : 0 < bound by rewrite /bound; have := normr_ge0 b; lra.
    have regular_mu := borel_regular_is_regular measure_mu (radon_borel_regular measure_mu radon_mu).
    have upper := @nonnegative_density_set_upper_bound R X mu nu measure_mu
      (fun x => (w x)%:E) K bound regular_mu
      (real_finite_density_total_laws (measure_with_density_laws mu H)) bound_pos.
    have nu_bound : (nu K <= bound%:E * mu K)%E.
      apply: upper=> x hx; rewrite lee_fin.
      have radius_bound := hb (N x) (imageP N hx).
      change (is_true (`|N x| <= b)) in radius_bound.
      rewrite (ger0_norm (inner_norm_nonnegative P x)) in radius_bound.
      have hw := (andP (bounds_w x)).2.
      rewrite /bound; have := ler_norm b; lra.
    have finite_mu : mu K \is a fin_num.
      by rewrite (ge0_fin_numE (measure_nonnegative measure_mu K));
        exact: (@radon_compact_finite R X mu radon_mu K compact_K).
    apply: le_lt_trans nu_bound _.
    by rewrite -(fineK finite_mu) -EFinM ltry.
  exact: (@countable_compact_finite_radon_density R X mu nu measure_mu radon_mu H C O
    (measure_with_density_laws mu H) (measurable_partial_real_embedding measure_mu measurable_w)
    (@continuous_radon_density_nonnegative R X mu measure_mu w (fun x => (andP (bounds_w x)).1))
    compact_finite C_compact open_O sub_OC cover_C cover_O).
have bound_moment := allard_radial_variation_moment_bound bounded.
split.
- apply: density_radon=> // x.
  apply/andP; split; first by rewrite le_max lexx orbT.
  rewrite ge_max (inner_norm_nonnegative P x) andbT.
  exact: le_trans (ler_norm (moment x)) (bound_moment x).
- apply: density_radon=> // x.
  apply/andP; split; first by rewrite le_max lexx orbT.
  rewrite ge_max (inner_norm_nonnegative P x) andbT.
  by apply: le_trans (ler_norm (-moment x)) _; rewrite normrN.
Qed.

End MeasuredMoment.
End AllardRadialVariationDensity.
