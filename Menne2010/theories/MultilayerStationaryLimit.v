(** Menne (2010), final contradiction of Lemma 3.6, p. 383.
    The small-radius union has the sum of the central
    multiplicities as its density. The disjoint unit slices
    contribute at least that same normalised mass. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates Hom DualMapHaarMeasure NormMetricScaleContinuity MetricSubsetBackground
  EuclideanBallVolume MetricClosedBalls MetricDensities CoveringFamilyUP MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureFiniteAdditivity MeasureAlmostUP RadonMeasureUP RadonBorelRegularity TopologicalBorel BorelRegularMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardPlaneCarrier AllardRectifiableSeries
  AllardFirstVariationFunctional.
From Menne2010 Require Import MultilayerStationaryCone MultilayerSmallBallSum StationaryCentreBallMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerStationaryLimit.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation B x r := (@metric_open_ball R X x r).
Local Notation L x := [set y : X | P (y-x) = y-x].
Variable F : {fset X}.
Local Notation U r := (\bigcup_(x in [set` F]) B x r).

Theorem menne_3_6_stationary_limit_contradiction (V : set GB -> \bar R) (Q : nat) (delta s : R) :
  (0 < k)%N -> 0 < delta -> s < 1 -> is_integral_varifold V ->
  (forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x)) ->
  (forall x, x \in F -> is_stationary_in V (B x 1) /\
    measure_almost_everywhere_on V (pi @^-1` B x 1) [set z : GB | z.2 = T]) ->
  (forall r, 0 < r <= 1 -> (((Q%:R-1+delta/2)*omega*r^+k)%:E <= varifold_weight V (U r))%E) ->
  (varifold_weight V (U 1) <= ((Q%:R-delta)*omega)%:E)%E -> False.
Proof.
move=> k0 delta0 s1 integral_V slopes stationary lower upper.
pose mu := varifold_weight V.
have [measure_mu radon_mu] := allard_3_1 integral_V.1.
have measured_ball x r : measure_measurable mu (B x r).
  exact: (@radon_open_measurable R X mu radon_mu _ (@metric_open_ball_open R X x r)).
have local (i : F) : exists q : nat,
    mu (B (val i) 1 `&` L (val i)) = (q%:R*omega)%:E /\
    exists d, 0 < d /\ forall r, 0 < r < d -> mu (B (val i) r) = (q%:R*(omega*r^+k))%:E.
  have [stationary_i plane_i] := stationary _ (valP i).
  have [q [d [d0 [_ [full small]]]]] := @menne_3_6_stationary_centre_ball_mass R k l T V
    (val i) 1 k0 ltr01 integral_V stationary_i plane_i.
  exists q; split; first by move: full; rewrite expr1n mulr1.
  by exists d.
have [theta values] := choice local.
have [d [d0 small]] := @menne_3_6_small_ball_multiplicity_sum R X F k mu theta measure_mu
  (fun x r _ _ => measured_ball x r) (fun i => (values i).2).
pose r := Num.min d 1 / 2.
have min0 : 0 < Num.min d 1 by rewrite lt_min d0 ltr01.
have r0 : 0 < r by rewrite /r divr_gt0 ?ltr0n.
have r_min : r < Num.min d 1 by rewrite /r ltr_pdivrMr ?ltr0n //; lra.
have rd : r < d := lt_le_trans r_min (ltac:(by rewrite ge_min lexx) : Num.min d 1 <= d).
have r1 : r <= 1 := le_trans (ltW r_min) (ltac:(by rewrite ge_min lexx orbT) : Num.min d 1 <= 1).
pose total := (\sum_(i : F) theta i)%N.
have lower_total : Q%:R-1+delta/2 <= (total%:R : R).
  have below := lower r (andb_true_intro (conj r0 r1)).
  rewrite /mu in small.
  move: below; rewrite (small r (andb_true_intro (conj r0 rd))) lee_fin -mulrA.
  by rewrite (ler_pM2r (@metric_ball_density_denominator_positive R k r r0)).
pose slice x := B x 1 `&` L x.
have measured_slice x : measure_measurable mu (slice x).
  have continuous_shift : continuous (fun y : X => (y-x : X)).
    apply: (@metric_fixed_lipschitz_continuous R X X _ 1 ler01)=> u v.
    by rewrite !inner_metric_distanceE opprB addrA subrK mul1r.
  have closed_L : closed (L x).
    exact: (@preimage_closed X X (fun y : X => (y-x : X)) _ (fun y _ => continuous_shift y)
      (@allard_plane_carrier_closed R n k T)).
  have measured_L := borel_regular_borel_measurable measure_mu (radon_borel_regular measure_mu radon_mu)
    (closed_borel_set closed_L).
  exact: (@measure_measurable_intersection R X mu measure_mu _ _ (measured_ball x 1) measured_L).
have disjoint x y : x \in F -> y \in F -> x != y -> forall z, slice x z -> slice y z -> False.
  move=> Fx Fy different z [_ zx] [_ zy].
  exact: (@menne_3_11_disjoint_central_layers R k l T s x y s1 different (slopes x y Fx Fy) z zx zy).
have subset : (\bigcup_(x in [set` F]) slice x) `<=` U 1.
  by move=> z [x Fx [near _]]; exists x.
have bound := le_trans (@measure_mono R X mu measure_mu _ _ subset) upper.
rewrite (@measure_finite_disjoint_additivity R X X mu measure_mu slice F (fun x _ => measured_slice x) disjoint)
  big_seq_fsetE in bound.
have term (i : F) : mu (slice (val i)) = ((theta i)%:R*omega)%:E := (values i).1.
have sum_value : (\sum_(i : F) mu (slice (val i)))%E =
    (\sum_(i : F) (((theta i)%:R*omega)%:E))%E.
  by apply: eq_bigr=> i _; exact: term.
have omega0 := (@euclidean_unit_ball_volumeE R k).2.
rewrite sum_value sumEFin -big_distrl -natr_sum lee_fin (ler_pM2r omega0) in bound.
have total_Q : (total < Q)%N by rewrite -(@ltr_nat R); rewrite /total; lra.
have total_not_enough : (total%:R : R)+1 <= Q%:R.
  by rewrite natr1 ler_nat.
rewrite /total in total_not_enough; lra.
Qed.

End MultilayerStationaryLimit.
