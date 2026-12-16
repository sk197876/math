(** Menne (2010), proof of Lemma 3.15(5), pp. 395–396.
    The limiting full fibre has total upper density at least
    Q minus 1/4, which excludes a short fibre at the same base point. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  MetricSubsetBackground MetricClosedBalls MetricDensities EuclideanBallVolume
  MetricDensityNumericalBounds MeasureUP MeasureBasic NonnegativeSum NonnegativeSumProduct
  FiniteCoverMeasureBounds.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalWeightRegularity AllardLocalIntegralDensity.
From Menne2010 Require Import MatchingMetric ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Approximation315Function Approximation315Null
  Approximation315LimitFibre Approximation315FibreMassLimit Approximation315FiniteDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ClosureShort.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n+m)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+m))).
Local Notation Xn := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation GA := (projection_grassmann R (n+m) n).
Local Notation point := (@grassmann_bundle_point R (n+m) n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation Ball := (@metric_closed_ball R X).
Variables (T : GA) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T pi sigma.
Variable U : set X.
Variable V : set (@metric_subset R GB (point @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation upper := (upper_metric_density n mu).
Variables (A : set X) (Q : nat) (a : X) (r L : R).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation Z := (@menne_3_15_Z R n m pi U V A Q a r).
Local Notation f := (menne_3_15_f mu pi sigma A Q).
Local Notation Xs y := (menne_3_15_positive_fibre mu pi A y).
Local Notation positive := [set x : X | A x /\ (0 < upper x)%E].

(** Source for [menne_3_15_closure_excludes_short]: Menne (2010),
    proof of Lemma 3.15(5), p. 396. Apply the mass lower bound
    from Lemma 3.11 to the limiting fibre, then pass to upper densities. *)
Theorem menne_3_15_closure_excludes_short :
  open U -> is_local_integral_varifold V -> (mu U < +oo)%E ->
  0 < r -> 0 <= L -> closure positive `<=` A ->
  (forall z w : Xn, Y z -> Y w ->
    menne_matching_distance (f z) (f w) <= L * mdist z w) ->
  (forall w, Y w -> forall t, 0 < t < 2*r ->
    (((Q%:R - 1/4) * omega * t ^+ n)%:E <=
      mu (\bigcup_(x in Xs w) Ball x t))%E) ->
  forall y, closure Y y -> ~ Z y.
Proof.
move=> open_U integral_V finite_U r0 L0 closed_good lip mass y cl_y short_y.
have measure_mu := allard_local_weight_is_measure integral_V.1.
have regular_mu := allard_local_weight_borel_regular open_U integral_V.1.
have total_eq : mu setT = mu U.
  rewrite !allard_local_weightE.
  congr (V _); apply/seteqP; split=> // z _.
  exact: set_valP z.
have finite_mu : (mu setT < +oo)%E by rewrite total_eq.
have [I [x [injective_x [in_fibre near]]]] :=
  @menne_3_15_limit_fibre R n m T pi sigma projections mu A Q a r L y
    L0 cl_y closed_good lip.
have natural i : menne2012_natural_density mu (x i).
  exact: short_y.2.2 _ (in_fibre i).
have upper_fine i : ((fine (upper (x i)))%:E) = upper (x i).
  have [j [-> _]] := natural i.
  by [].
have lower t : 0 < t < 2*r ->
    (((Q%:R - 1/4) * (omega * t ^+ n))%:E <= mu (\bigcup_i Ball (x i) t))%E.
  move=> t_range.
  pose family := [set D : set X | exists w, Y w /\ D = Xs w].
  apply: (@menne_3_15_fibre_mass_through_limit R X I x mu family _ t
    measure_mu regular_mu finite_mu).
  - move=> e e0; have [w [Yw w_close]] := near e e0.
    by exists (Xs w); split=> //; exists w.
  - by move=> E [w [Yw ->]]; rewrite mulrA; exact: (@mass w Yw t t_range).
have density_bound := @menne_3_15_finite_fibre_density R X I mu n x
  (fun i => fine (upper (x i))) (Q%:R - 1/4) (2*r) measure_mu
  (ltac:(by rewrite mulr_gt0)) (fun i => ltac:(by rewrite upper_fine)) lower.
have sum_bound : ((\sum_i fine (upper (x i)))%:E <= (Q%:R - 1)%:E)%E.
  have upper0 z : (0 <= upper z)%E by exact: (metric_densities_nonnegative n z measure_mu).2.
  rewrite -sumEFin; under eq_bigr do rewrite upper_fine.
  rewrite -(@finite_type_nonnegative_sum R I (fun i => upper (x i)) (fun i => upper0 (x i))).
  rewrite -(@nonnegative_sum_injective_image R I X setT x upper
    (fun i j _ _ h => @injective_x i j h) (fun i _ => upper0 (x i))).
  apply: le_trans _ short_y.2.1.
  apply: nonnegative_sum_subset=> z [i _ <-]; exact: in_fibre i.
have upper_bound : (\sum_i fine (upper (x i))) <= Q%:R - 1.
  by move: sum_bound; rewrite lee_fin.
have strict : (Q%:R - 1 : R) < Q%:R - 1/4.
  rewrite ltrD2l ltrNr opprK ltr_pdivrMr ?ltr0n // mul1r ltr1n.
  by [].
by move: (lt_le_trans strict (le_trans density_bound upper_bound)); rewrite ltxx.
Qed.

End ClosureShort.
