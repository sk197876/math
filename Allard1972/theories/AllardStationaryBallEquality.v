(** Allard (1972), first step in 5.2(2), p. 447.
    Equality in the mass bound at the limiting radius
    makes the normalised mass constant at all smaller
    radii. Use the same argument at an arbitrary centre
    as needed in the proof of 5.3. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MetricDensities
  EuclideanBallVolume MeasureUP MeasureBasic PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardMonotonicityLemma
  AllardMonotonicityDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryBallEquality.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (varifold_weight (@allard_local_to_ambient R n k U V)).
Local Notation eta := (@allard_local_total_first_variation R n k U V).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Variable a : X.
Local Notation C := (metric_closed_ball a).
Local Notation B := (metric_open_ball a).
Local Notation ratio t := ((t^+k)^-1 * fine (mu (C t))).

(** The stationary mass comparison in the proof of 5.3, p. 449.
    Compare the closed balls of lower radius with the mass
    of the outer open ball and take the left limit at its radius. *)
Lemma allard_stationary_normalised_mass_bound (r t M : R) :
  open U -> allard_local_varifold V -> eta U = 0%E ->
  0 < t < r -> B r `<=` U -> (mu (B r) <= M%:E)%E -> ratio t*r^+k <= M.
Proof.
move=> open_U is_V stationary /andP [t0 tr] inside bound.
have measure_mu := allard_local_weight_is_measure is_V.
have inside_ball s : s < r -> C s `<=` U.
  by move=> sr x hx; exact: inside x (le_lt_trans hx sr).
have finite_ball s : s < r -> mu (C s) \is a fin_num.
  move=> sr; rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
  have sub : C s `<=` B r by move=> x hx; exact: le_lt_trans hx sr.
  apply: le_lt_trans (le_trans (measure_mono measure_mu sub) bound) _.
  by rewrite ltey.
have ratio0 : 0 <= ratio t.
  apply: mulr_ge0; first by rewrite invr_ge0 exprn_ge0 ?ltW.
  exact: (fine_ge0 (measure_nonnegative measure_mu (C t))).
apply: (@allard_power_left_limit R (ratio t) M t r k ratio0 t0 tr)=> s ts sr.
have s0 := lt_le_trans t0 ts.
have [_ [_ monotonicity _]] := @allard_5_1_2 R n k U V a s
  open_U is_V stationary s0 (inside_ball s sr).
have normalized := monotonicity t s t0 ts (inside_ball s sr).
have pow_s0 : 0 < s^+k by rewrite exprn_gt0.
have compare := ler_wpM2r (ltW pow_s0) normalized.
have h : ratio s*s^+k = fine (mu (C s)).
  by rewrite mulrAC mulVf ?gt_eqF // mul1r.
rewrite h in compare.
apply: le_trans compare _; rewrite -lee_fin (fineK (finite_ball _ sr)).
apply: le_trans _ bound; apply: (measure_mono measure_mu)=> x hx.
exact: le_lt_trans hx sr.
Qed.

Theorem allard_5_2_2_radial_mass_constant (r c : R) :
  open U -> allard_local_varifold V -> eta U = 0%E ->
  0 < r -> B r `<=` U -> partial_function_graph (metric_density k mu) a c%:E ->
  (mu (B r) <= (c*alpha*r^+k)%:E)%E ->
  forall t, 0 < t < r -> ratio t = c*alpha.
Proof.
move=> open_U is_V stationary r0 inside density bound t /andP [t0 tr].
have inside_ball s : s < r -> C s `<=` U.
  by move=> sr x hx; exact: inside x (le_lt_trans hx sr).
have [_ [c' [density_t lower_t]]] :=
  @allard_5_1_2_monotonicity R n k U V a t open_U is_V stationary t0 (inside_ball t tr).
have c'E : c' = c := EFin_inj (partial_function_single_valued density_t density).
have lower : c*alpha <= ratio t by rewrite mulrC -c'E; exact: lower_t t t0 (lexx t).
have range_t : 0 < t < r by rewrite t0 tr.
have limit := @allard_stationary_normalised_mass_bound r t (c*alpha*r^+k)
  open_U is_V stationary range_t inside bound.
apply/le_anti/andP; split=> //.
by move: limit; rewrite ler_pM2r ?exprn_gt0.
Qed.

End StationaryBallEquality.
