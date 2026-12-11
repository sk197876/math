(** Allard (1972), proof of 5.3, pp. 449–450.
    For a conical stationary varifold, contract a ball
    toward the origin and use 5.1(2) at the contracted
    centre. This bounds the normalised mass at every
    interior centre by the normalised mass at the origin.
    Equality at the good centres gives radial tangency
    about those centres. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MetricDensities
  EuclideanBallVolume MeasureUP MeasureBasic MeasureAlmostUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardMonotonicityDensity
  AllardMonotonicityLemma
  AllardStationaryBallEquality AllardStationaryRadialTangency AllardStationaryConeLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryConicalDensity.
Variables (R : realType) (n k : nat) (r : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation A := (metric_open_ball (0:X) r).
Local Notation L := (@metric_subset R GB (pi @^-1` A)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k A V).
Local Notation mu := (varifold_weight ambient).
Local Notation eta := (@allard_local_total_first_variation R n k A V).
Local Notation C := (@metric_closed_ball R X).
Local Notation B := (@metric_open_ball R X).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation ratio a t := ((t^+k)^-1 * fine (mu (C a t))).

Theorem allard_5_3_conical_mass_bound (a : X) (t : R) :
  0 < r -> allard_local_varifold V -> eta A = 0%E -> (mu A < +oo)%E ->
  (forall (b : X) u lambda, C b u `<=` A -> 0 < lambda < 1 ->
    mu (C (lambda *: b) (lambda*u)) = ((lambda^+k)%:E * mu (C b u))%E) ->
  0 < t < r-N a -> ratio a t*r^+k <= fine (mu A).
Proof.
move=> r0 is_V stationary finite_mass conical /andP [t0 tr].
have measure_mu := allard_local_weight_is_measure is_V.
have open_A : open A := metric_open_ball_open (0:X) r.
have origin x : mdist (0 : X) x = N x.
  by rewrite inner_metric_distanceE sub0r inner_normN.
have a0 := inner_norm_nonnegative IP a.
have ar : N a < r by lra.
have inside_C : C a t `<=` A.
  move=> x ax; have d := le_trans (metric_triangle (0 : X) a x) (lerD (lexx _) ax).
  change (is_true (mdist (0:X) x < r)).
  rewrite (origin a) in d; apply: le_lt_trans d _; lra.
have mass_val : mu A = (fine (mu A))%:E.
  by rewrite fineK // (ge0_fin_numE (measure_nonnegative measure_mu A)).
have finite_C : mu (C a t) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
  exact: le_lt_trans (measure_mono measure_mu inside_C) finite_mass.
have ratio0 : 0 <= ratio a t.
  apply: mulr_ge0; first by rewrite invr_ge0 exprn_ge0 ?ltW.
  exact: fine_ge0 (measure_nonnegative measure_mu _).
have a_bounds : 0 <= N a < r by rewrite a0 ar.
apply: (@allard_5_3_contracted_centre_limit R k (N a) r (ratio a t) (fine (mu A)) a_bounds ratio0).
move=> lambda lambda01.
have [lambda0 lambda1] := andP lambda01.
pose b : X := lambda *: a.
pose R' := r-lambda*N a.
have b_norm : N b = lambda*N a by rewrite /b inner_normZ gtr0_norm.
have lb : 0 < lambda*t < R'.
  apply/andP; split; first by rewrite mulr_gt0.
  have lt1 : lambda*(t+N a) < r.
    have tNa0 : 0 <= t+N a by lra.
    apply: le_lt_trans (ler_wpM2r tNa0 (ltW lambda1)) _.
    rewrite mul1r; lra.
  rewrite /R'; nra.
have inside_B : B b R' `<=` A.
  move=> x bx.
  have d := metric_triangle (0 : X) b x.
  rewrite (origin b) b_norm in d.
  change (is_true (mdist (0:X) x < r)).
  apply: le_lt_trans d _; change (is_true (mdist b x < R')) in bx.
  rewrite /R' in bx; lra.
have outer_bound : (mu (B b R') <= (fine (mu A))%:E)%E.
  have compare := @measure_mono R X mu measure_mu (B b R') A inside_B.
  by rewrite mass_val in compare.
have compare := @allard_stationary_normalised_mass_bound R n k A V b R' (lambda*t) (fine (mu A))
  open_A is_V stationary lb inside_B outer_bound.
have scaled := conical a t lambda inside_C lambda01.
have scale_value : fine (mu (C b (lambda*t))) = lambda^+k*fine (mu (C a t)).
  by rewrite /b scaled -(fineK finite_C) -EFinM.
have scaled_ratio : ratio b (lambda*t) = ratio a t.
  rewrite scale_value exprMn invfM.
  have nonzero : lambda^+k != 0 by rewrite gt_eqF // exprn_gt0.
  have rearrange : (lambda^+k)^-1*(t^+k)^-1*(lambda^+k*fine (mu (C a t))) =
      ((lambda^+k)^-1*lambda^+k)*((t^+k)^-1*fine (mu (C a t))) by ring.
  by rewrite rearrange mulVf // mul1r.
by rewrite scaled_ratio in compare.
Qed.

Theorem allard_5_3_radial_tangency_at_good_centre (a : X) (t c : R) :
  0 < r -> allard_local_varifold V -> eta A = 0%E -> (mu A < +oo)%E ->
  (forall (b : X) u lambda, C b u `<=` A -> 0 < lambda < 1 ->
    mu (C (lambda *: b) (lambda*u)) = ((lambda^+k)%:E * mu (C b u))%E) ->
  0 < t < r-N a -> partial_function_graph (metric_density k mu) a c%:E ->
  fine (mu A) <= c*alpha*r^+k ->
  measure_almost_everywhere_on ambient (pi @^-1` C a t)
    [set z : GB | (set_val z.2 : Hom E E) (z.1-a) = z.1-a].
Proof.
move=> r0 is_V stationary finite_mass conical trange density centre.
have bound := @allard_5_3_conical_mass_bound a t r0 is_V stationary finite_mass conical trange.
have [t0 tr] := andP trange.
have open_A : open A := metric_open_ball_open (0:X) r.
have C_A : C a t `<=` A.
  move=> x ax; have d := le_trans (metric_triangle (0 : X) a x) (lerD (lexx _) ax).
  rewrite (inner_metric_distanceE (0:X) a) sub0r inner_normN in d.
  change (is_true (mdist (0:X) x < r)).
  apply: le_lt_trans d _; lra.
have [_ [c' [at_c' lower]]] :=
  @allard_5_1_2_monotonicity R n k A V a t open_A is_V stationary t0 C_A.
have same : c' = c := EFin_inj (partial_function_single_valued at_c' density).
have equal : ratio a t = c*alpha.
  apply/le_anti/andP; split.
  - by move: (le_trans bound centre); rewrite ler_pM2r ?exprn_gt0.
  - by rewrite mulrC -same; exact: lower t t0 (lexx t).
exact: (@allard_5_1_2_tangency_of_equal_ball R n k A V a t c open_A is_V stationary t0 C_A density equal).
Qed.

End StationaryConicalDensity.
