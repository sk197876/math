(** Menne (2010), proof of Lemma 3.6, pp. 382–383.
    On a small ball about a centre, the local layer description
    of 3.1 gives exactly the central layer's multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates Hom DualMapHaarMeasure NormMetricScaleContinuity MetricSubsetBackground
  EuclideanBallVolume RealPower RealPowerContinuity RealPowerNaturalHausdorff
  MetricClosedBalls CoveringFamilyUP HausdorffMeasure
  HausdorffIsometricBijection MeasureUP MeasureBasic MeasureSupport MeasureSupportUP
  RadonSupport RadonMeasureUP MeasureNullModification MetricDensities PartialFunctionUP
  MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalComplement
  AllardRectifiableSeries AllardFirstVariationFunctional.
From Menne2010 Require Import FlatLayerStationaryBall StationaryLayerBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryCentreBallMass.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation H := (@hausdorff_measure R X k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Local Notation GB := (grassmann_bundle R n k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation N := (inner_norm IP).
Local Notation Q := (orthogonal_projector_perp P).
Local Notation B a r := (@metric_open_ball R X a r).
Local Notation L a := [set x : X | P (x-a) = x-a].

Lemma menne_central_affine_ball_volume (a : X) (r : R) :
  (0 < k)%N -> 0 < r -> H (B a r `&` L a) = (omega*r^+k)%:E.
Proof.
move=> k0 r0.
pose A := B (0:X) r `&` [set x : X | P (x-0) = x-0].
pose translate (x : X) : X := x+a.
pose back (x : X) : X := x-a.
have cancel1 : cancel translate back by move=> y; rewrite /translate /back addrK.
have cancel2 : cancel back translate by move=> y; rewrite /translate /back subrK.
have distance x y : mdist (translate x) (translate y) = mdist x y.
  by rewrite !inner_metric_distanceE /translate opprD addrACA addrN addr0.
have centre : translate (0:X) = a by rewrite /translate add0r.
have image : translate @` A = B a r `&` L a.
  apply/seteqP; split=> x.
  - move=> [y [near on_plane] <-].
    split; first by rewrite /metric_open_ball /mkset -centre distance.
    change (P (back (translate y)) = back (translate y)).
    change (P (y-0) = y-0) in on_plane.
    by rewrite cancel1; move: on_plane; rewrite subr0.
  - move=> [near on_plane]; exists (back x); last exact: cancel2.
    split; first by rewrite /metric_open_ball /mkset -distance centre cancel2.
    by rewrite /mkset !subr0.
rewrite -image (@hausdorff_bijective_isometry_invariance R X X translate back cancel1 cancel2 distance).
have [_ volume] := @menne_3_7_stationary_layer_ball_volume R n k T (0:X) r k0 (linear0 (hom_as_linear P)) r0.
rewrite /A setIC volume inner_norm0 r0.
rewrite expr0n // subr0 real_power_square_half ?ltW //; last by rewrite ltr0n.
by rewrite real_power_natural_exponent ?ltW.
Qed.

Theorem menne_3_6_stationary_centre_ball_mass (V : set GB -> \bar R) (a : X) (r : R) :
  (0 < k)%N -> 0 < r -> is_integral_varifold V -> is_stationary_in V (B a r) ->
  measure_almost_everywhere_on V (@grassmann_bundle_point R n k @^-1` B a r) [set z : GB | z.2 = T] ->
  exists (q : nat) (d : R), 0 < d /\
    partial_function_graph (metric_density k (varifold_weight V)) a q%:R%:E /\
    varifold_weight V (B a r `&` L a) = (q%:R*(omega*r^+k))%:E /\
    forall rho, 0 < rho < d -> varifold_weight V (B a rho) = (q%:R*(omega*rho^+k))%:E.
Proof.
move=> k0 r0 integral_V stationary plane.
pose mu := varifold_weight V.
pose S := measure_support mu.
pose U := B a r.
pose normal (x : X) : X := x-P x.
have a_U : U a by rewrite /U /metric_open_ball /mkset mdistxx.
have [measure_mu radon_mu] := allard_3_1 integral_V.1.
have [_ isolated slice] := @menne_3_1_stationary_ball R k l V T a r integral_V r0 stationary plane.
have [q [support multiplicity mass]] := slice a a_U.
have a_L : L a a by change (P (a-a) = a-a); rewrite subrr -hom_as_linearE linear0.
have density := multiplicity a (conj a_U a_L).
have full_layer : mu (B a r `&` L a) = (q%:R*(omega*r^+k))%:E.
  rewrite /mu mass; last by move=> x near.
  by rewrite (@menne_central_affine_ball_volume a r k0 r0) -EFinM.
case: (pselect (S a))=> support_a; last first.
  have zero_q : q = 0%N.
    apply/eqP; rewrite -leqn0 leqNgt; apply/negP=> q0.
    exact: support_a (support.2 q0).
  have [O [open_O [Oa null_O]]] : exists O : set X, open O /\ O a /\ mu O = 0%E.
    apply: contrapT=> no_null; apply: support_a.
    apply: (measure_support_neighborhood_law (measure_support_specification mu) a).2=> O open_O Oa null_O.
    by apply: no_null; exists O; split=> //; split.
  have near_O : nbhs a O by move: open_O; rewrite openE=> h; exact: h a Oa.
  have /nbhs_ballP [d d0 ball_O] := near_O.
  exists q, d; split=> //; split; first exact: density.
  split; first exact: full_layer.
  move=> rho /andP[_ smaller].
  have subset : B a rho `<=` O.
    by move=> x near; apply: ball_O; rewrite ballEmdist; exact: lt_trans near smaller.
  by rewrite (measure_null_subset measure_mu subset null_O) zero_q mul0r.
have point : (normal @` (U `&` S)) (normal a) by exists a.
have [O [open_O Oa isolate]] := isolated _ point.
have norm_continuous : continuous normal.
  have same : normal = (Q : X -> X) by apply: funext=> x; rewrite orthogonal_projector_perpE.
  rewrite same; exact: (finite_linear_continuous IP IP (@coordinate_basisP R n) (hom_as_linear Q)).
have open_domain : open (U `&` normal @^-1` O).
  apply: openI (@metric_open_ball_open R X a r) _.
  exact: (@continuousP X X normal).1 norm_continuous _ open_O.
have near_domain : nbhs a (U `&` normal @^-1` O).
  by move: open_domain; rewrite openE=> h; exact: h a (conj a_U Oa).
have /nbhs_ballP [d d0 in_domain] := near_domain.
exists q, d; split=> //; split; first exact: density.
split; first exact: full_layer.
move=> rho /andP[rho0 smaller].
have subset : B a rho `<=` U `&` normal @^-1` O.
  by move=> x near; apply: in_domain; rewrite ballEmdist; exact: lt_trans near smaller.
have support_layer x : B a rho x -> S x -> L a x.
  move=> near Sx; have [Ux Ox] := subset x near.
  have projected : (normal @` (U `&` S)) (normal x) by exists x.
  have in_singleton : [set normal a] (normal x) by rewrite -isolate; split.
  change (normal x = normal a) in in_singleton.
  change (P (x-a) = x-a).
  have zero : Q (x-a) = 0.
    rewrite -(hom_as_linearE Q) linearB !hom_as_linearE !orthogonal_projector_perpE.
    by change (normal x-normal a = 0); rewrite in_singleton subrr.
  by move/eqP: zero; rewrite orthogonal_projector_perpE subr_eq0=> /eqP <-.
have smaller_mass : mu (B a rho) = mu (B a rho `&` L a).
  apply: (@measure_null_modification_value R X mu measure_mu _ _ (~` S)).
  - exact: radon_support_complement_null measure_mu radon_mu.
  - move=> x double_negation.
    have Sx : S x by apply: contrapT=> off; exact: double_negation off.
    by split=> [near|[near _]] //; split=> //; exact: support_layer.
change (mu (B a rho) = (q%:R*(omega*rho^+k))%:E).
rewrite smaller_mass /mu mass; last by move=> x [near Lx]; split; [exact: (subset x near).1|exact: Lx].
by rewrite (@menne_central_affine_ball_volume a rho k0 rho0) -EFinM.
Qed.

End StationaryCentreBallMass.
