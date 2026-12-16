(** Menne (2009), Lemma 2.6, pp. 256–257. The argument
    indicated by the source, namely the variant of
    Allard's 8.4 with Menne's 2.5 in place of Allard's
    8.3, gives the density lower bound in an open ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MetricDensities
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP MeasureSupport
  HausdorffMeasure RectifiableSetUP NonnegativeSum RealPower ExtendedPositivePower EuclideanBallVolume.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardLocalVarifolds AllardCompactnessStatement AllardLocalWeightRegularity
  AllardLocalFirstVariation AllardFirstVariationFunctional.
From Menne2009 Require Import RadialDensityLowerBound DensityCompactNormalisation DensityCompactThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityCompactLowerBound.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation HK := (@hausdorff_measure R X k.+1).
Local Notation weight U V := (@local_varifold_weight R n k.+1 U V).
Local Notation variation U V := (@allard_local_total_first_variation R n k.+1 U V).
Local Notation alpha := (euclidean_unit_ball_volume R k.+1).
Local Notation p := (1-k.+1%:R^-1 : R).
Local Notation density phi := [set x : X |
  exists2 z, partial_function_graph (metric_density k.+1 phi) x z & (1 <= z)%E].

Local Lemma menne2009_2_6_power_monotone (j : nat) (x y : R) : 0 <= x -> x <= y ->
  real_power x (1-j.+1%:R^-1) <= real_power y (1-j.+1%:R^-1).
Proof.
move=> x0 xy; case: j=> [|j]; first by rewrite invr1 subrr !real_power_zero_exponent.
have positive : 0 < 1-j.+2%:R^-1 :> R by rewrite subr_gt0 invf_lt1 ?ltr0n // ltr1n.
by have := @extended_positive_power_monotone R x%:E y%:E _ x0 xy positive; rewrite /= lee_fin.
Qed.

Theorem menne2009_2_6_density_lower_bound (gamma delta : R) :
  0 < gamma -> 0 < delta ->
  (forall W : set GB -> \bar R, let phi := varifold_weight W in
    is_rectifiable_varifold W -> (phi setT < +oo)%E -> (total_first_variation W setT < +oo)%E ->
    (phi (density phi) <= gamma%:E * extended_positive_power (phi setT) k.+1%:R^-1 *
      total_first_variation W setT)%E) ->
  exists epsilon : R, 0 < epsilon /\
  forall (a : X) (r : R) (V : set (L (metric_open_ball a r)) -> \bar R)
    (c : nat -> R) (E : nat -> set X),
    let U := metric_open_ball a r in
    let mu := weight U V in
    let eta := variation U V in
    0 < r -> allard_local_varifold V ->
    (forall K : set X, compact K -> K `<=` U -> (eta K < +oo)%E) ->
    (forall i, 0 < c i) -> (forall i, E i `<=` U) ->
    (forall i, measure_measurable HK (E i)) ->
    (forall i K, compact K -> K `<=` U -> is_measure_m_rectifiable HK k.+1 (E i `&` K)) ->
    (forall A : set (L U), V A = nonnegative_sum [set: nat]
      (fun i => ((c i)%:E * @set_varifold R n k.+1 (E i) ((set_val : L U -> GB) @` A))%E)) ->
    measure_almost_everywhere_on mu U (density mu) -> measure_support mu a ->
    (forall t, 0 < t < r ->
      (eta (metric_closed_ball a t) <= ((2*gamma)^-1)%:E *
        extended_positive_power (mu (metric_closed_ball a t)) p)%E) ->
    (eta U <= epsilon%:E * extended_positive_power (mu U) p)%E ->
    (((1-delta)*alpha*r^+k.+1)%:E <= mu U)%E.
Proof.
move=> gamma0 delta0 iso.
have alpha0 := (euclidean_unit_ball_volumeE R k.+1).2.
pose M := (1-delta)*alpha.
case: (ltP M 0)=> [M_neg|M0].
  exists 1; split; first exact: ltr01.
  move=> a r V c E U mu eta r0 is_V *.
  apply: le_trans _ (measure_nonnegative (allard_local_weight_is_measure is_V) U).
  rewrite -/M lee_fin.
  apply: mulr_le0_ge0 (ltW M_neg) _.
  by rewrite exprn_ge0 ?ltW.
have M_alpha : M < alpha.
  have pos : 0 < delta*alpha by rewrite mulr_gt0.
  rewrite /M; nra.
pose epsilon_rad := (2*gamma)^-1.
have eps_rad_E : epsilon_rad = gamma^-1/2 by rewrite /epsilon_rad invfM mulrC.
have eps_rad : 0 < epsilon_rad < gamma^-1.
  have positive_inverse : 0 < gamma^-1 by rewrite invr_gt0.
  rewrite eps_rad_E; apply/andP; split.
  - by rewrite divr_gt0 ?ltr0n.
  - rewrite ltr_pdivrMr ?ltr0n //; lra.
pose C := ((gamma^-1-epsilon_rad)/k.+1%:R)^+k.+1.
have C0 : 0 < C.
  rewrite /C exprn_gt0 // divr_gt0 ?ltr0n ?subr_gt0 //.
  exact: (andP eps_rad).2.
have [e [e0 uniform]] := @menne2009_2_6_uniform_variation_threshold R n k.+1 M C
  (ltac:(by rewrite M0 M_alpha)) C0.
pose P := real_power M p.
have P0 : 0 <= P by exact: real_power_nonnegative.
pose epsilon := e/(P+1).
have epsilon0 : 0 < epsilon by rewrite /epsilon divr_gt0 // ltr_wpDl.
exists epsilon; split=> //.
move=> a r V c E U mu eta r0 is_V finite_eta c0 E_U meas_E rect_E representation
  density_mu support_a small_rad variation_mu.
rewrite -/M leNgt; apply/negP=> smaller_mass.
have radial t : 0 < t < r -> ((C*t^+k.+1)%:E <= mu (metric_closed_ball a t))%E.
  move=> t_range; rewrite /C -exprMn.
  exact: (@menne2009_2_5_radial_density_growth R n k a r V gamma epsilon_rad c E gamma0 eps_rad iso
    is_V finite_eta c0 E_U meas_E rect_E representation density_mu support_a small_rad t t_range).
have lower_density : measure_almost_everywhere_on mu U
    [set x | (1 <= lower_metric_density k.+1 mu x)%E].
  apply: (measure_null_subset (allard_local_weight_is_measure is_V) _ density_mu).
  move=> x [Ux fail]; split=> //; move=> [s ds s1]; apply: fail.
  have [_ value] := (@metric_density_graph R X k.+1 mu x s).1 ds.
  exact (eq_ind_r (fun v : \bar R => is_true ((1 <= v)%E)) s1 value).
have finite_mu : mu U \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative (allard_local_weight_is_measure is_V) _)).
  by apply: lt_trans smaller_mass _; rewrite ltey.
have nonneg : 0 <= fine (mu U) :=
  fine_ge0 (measure_nonnegative (allard_local_weight_is_measure is_V) U).
have real_upper : fine (mu U) <= M*r^+k.+1 by move: (ltW smaller_mass); rewrite -(fineK finite_mu) lee_fin.
have small_scaled : (eta U <= (epsilon*real_power (M*r^+k.+1) p)%:E)%E.
  apply: le_trans variation_mu _.
  rewrite -(fineK finite_mu) /extended_positive_power -EFinM lee_fin.
  have mono := @menne2009_2_6_power_monotone k (fine (mu U)) (M*r^+k.+1) nonneg real_upper.
  exact (ler_wpM2l (ltW epsilon0) mono).
have [W [is_W density_W mass_W variation_W radial_W]] :=
  @menne2009_2_6_normalise R n k.+1 a r M epsilon C V (ltn0Sn k) r0 M0 (ltW epsilon0)
    is_V lower_density smaller_mass small_scaled radial.
have epsilon_P : epsilon*P <= e.
  have P1 : 0 < P+1 by lra.
  have -> : epsilon*P = (P*e)/(P+1) by rewrite /epsilon [(e/(P+1))*P]mulrC mulrA.
  rewrite ler_pdivrMr //; nra.
have P_bound : ((epsilon*P)%:E <= e%:E)%E by rewrite lee_fin.
have small_W := le_trans variation_W P_bound.
by move: (lt_le_trans mass_W (uniform W is_W density_W radial_W small_W)); rewrite ltxx.
Qed.

End DensityCompactLowerBound.
