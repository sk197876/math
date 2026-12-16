(** Menne (2010), proof of Lemma 3.12(1), p. 388.
    The height gap confines the support in the open ball
    union to the central planes. Their disjoint disks have
    the prescribed sum of multiplicities. Apply sphere
    nullity to recover the mass of the closed ball union. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions cardinality
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Hom NormMetricScaleContinuity MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MeasureUP MeasureBasic
  MeasureSplit MeasureFiniteClosure MeasureFiniteAdditivity MeasureSupport MeasureAlmostUP MeasureAlmostBasic
  RadonMeasureUP RadonBorelRegularity RadonSupport TopologicalBorel BorelRegularMeasureUP HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardPlaneCarrier AllardRectifiableSeries
  AllardOrthogonalComplement AllardOrthogonalProjectors AllardProjectionGapDecomposition AllardFirstVariationFunctional.
From Menne2010 Require Import MultilayerStationaryCone MultilayerAdditionalDisk MultilayerStationaryShiftedSphere.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerStationaryUnionBalls.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation H := (@hausdorff_measure R X k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variables (T : projection_grassmann R n k) (V : set GB -> \bar R).
Local Notation P := (set_val T : Hom E E).
Local Notation Pperp := (orthogonal_projector_perp P).
Local Notation B x t := (@metric_open_ball R X x t).
Local Notation K x t := (@metric_closed_ball R X x t).
Local Notation L x := [set y : X | P (y-x) = y-x].
Local Notation mu := (varifold_weight V).
Local Notation S := (measure_support mu).
Variables (F : {fset X}) (theta : F -> nat).

Theorem menne_3_12_stationary_union_balls (tau : R) :
  (0 < k)%N -> 0 < tau < 1 -> is_integral_varifold V ->
  (forall x z, x \in F -> z \in F -> P (z-x) = 0) ->
  (forall x, x \in F -> is_stationary_in V (B x 1) /\
    measure_almost_everywhere_on V (pi @^-1` B x 1) [set z : GB | z.2 = T]) ->
  (forall i : F, forall A : set X, A `<=` B (val i) 1 `&` L (val i) ->
    mu A = (((theta i)%:R)%:E * H A)%E) ->
  (forall x y, x \in F -> B x tau y -> S y -> exists z, z \in F /\ L z y) ->
  mu (\bigcup_(x in [set` F]) K x tau) =
    ((((\sum_(i : F) theta i)%N)%:R)*(omega*tau^+k))%:E.
Proof.
move=> k0 /andP[tau0 tau1] integral_V flat stationary weights carriers.
have [measure_mu radon_mu] := allard_3_1 integral_V.1.
pose disk x := L x `&` K x tau.
pose D := \bigcup_(x in [set` F]) disk x.
pose U := \bigcup_(x in [set` F]) K x tau.
pose N0 := ~` S.
have support_null : mu N0 = 0%E := radon_support_complement_null measure_mu radon_mu.
pose sphere x := K x tau `\` B x tau.
pose A := \bigcup_(x in [set` F]) sphere x.
have sphere_null : mu A = 0%E.
  apply: (@measure_null_countable_union R X X mu measure_mu [set` F] sphere).
  - exact: finite_set_countable (finite_fset F).
  - move=> x Fx; have [stat_x plane_x] := stationary x Fx.
    exact: (@menne_3_12_stationary_shifted_sphere_null R k l T V x tau k0
      (andb_true_intro (conj tau0 tau1)) integral_V stat_x plane_x).
have norm_projection x : N (P x) <= N x.
  have rules := projection_grassmannP T.
  exact: (@allard_projector_nonexpansion R n P (orthogonal_projector_idempotent rules)
    (orthogonal_projector_symmetric rules) x).1.
have cross_ball x z y : x \in F -> z \in F -> L z y -> B x tau y -> K z tau y.
  move=> Fx Fz on_plane near.
  have same : P (y-x) = y-z.
    have split : y-x = (y-z)+(z-x) by rewrite addrA subrK.
    change (P (y-z) = y-z) in on_plane.
    by rewrite split -(hom_as_linearE P) linearD !hom_as_linearE on_plane (flat x z Fx Fz) addr0.
  move: near; rewrite /metric_open_ball /metric_closed_ball /mkset
    (metric_sym x y) (metric_sym z y) !inner_metric_distanceE=> bound.
  rewrite -same; exact: le_trans (norm_projection (y-x)) (ltW bound).
have U_cover : U `<=` D `|` (N0 `|` A).
  move=> y [x Fx in_K].
  case: (pselect (S y))=> support_y; last by right; left.
  case: (pselect (B x tau y))=> near; last by right; right; exists x.
  have [z [Fz on_z]] := carriers x y Fx near support_y.
  left; exists z=> //; split; first exact: on_z.
  exact: (cross_ball x z y Fx Fz on_z near).
have D_U : D `<=` U by move=> y [x Fx [_ near]]; exists x.
have mass : mu U = mu D.
  have lower : (mu D <= mu U)%E := @measure_mono R X mu measure_mu D U D_U.
  have upper : (mu U <= mu D)%E.
    have bound := @measure_binary_cover R X mu measure_mu U D (N0 `|` A) U_cover.
    by rewrite (measure_null_union measure_mu support_null sphere_null) adde0 in bound.
  by apply/le_anti/andP; split.
have B_measurable x : measure_measurable mu (K x tau).
  apply: (@borel_regular_borel_measurable R X mu measure_mu (radon_borel_regular measure_mu radon_mu)).
  exact: (closed_borel_set (@metric_closed_ball_closed R X x tau)).
have disk_measurable x : measure_measurable mu (disk x).
  apply: (@measure_measurable_intersection R X mu measure_mu); last exact: B_measurable.
  apply: (@borel_regular_borel_measurable R X mu measure_mu (radon_borel_regular measure_mu radon_mu)).
  apply: closed_borel_set.
  have shift_cont : continuous (fun y : X => (y-x : X)).
    apply: (@metric_fixed_lipschitz_continuous R X X _ 1 ler01)=> u v.
    by rewrite !inner_metric_distanceE opprB addrA subrK mul1r.
  exact: (@preimage_closed X X (fun y : X => (y-x : X)) _ (fun y _ => shift_cont y)
    (@allard_plane_carrier_closed R n k T)).
have disjoint x y : x \in F -> y \in F -> x != y -> forall z, disk x z -> disk y z -> False.
  move=> Fx Fy different z [Lx _] [Ly _].
  have slope : N (P (y-x)) <= 0*N (y-x) by rewrite (flat x y Fx Fy) inner_norm0 mul0r.
  exact: (menne_3_11_disjoint_central_layers ltr01 different slope Lx Ly).
have disk_mass (i : F) : mu (disk (val i)) = ((theta i)%:R*(omega*tau^+k))%:E.
  have inside : disk (val i) `<=` B (val i) 1 `&` L (val i).
    by move=> y [on_plane near]; split=> //; exact: le_lt_trans near tau1.
  have on_plane : L (val i) (val i) by rewrite /mkset subrr -hom_as_linearE linear0.
  by rewrite (weights i _ inside) (menne_3_12_parallel_disk_at_centre k0 on_plane (ltW tau0)) EFinM.
rewrite mass /D (@measure_finite_disjoint_additivity R X X mu measure_mu disk F
  (fun x _ => disk_measurable x) disjoint) big_seq_fsetE.
under eq_bigr do rewrite disk_mass.
by rewrite sumEFin -big_distrl -natr_sum.
Qed.

End MultilayerStationaryUnionBalls.
