(** Allard (1972), end of the proof of 5.3, p. 450.
    The constant plane measures obtained on two ellipsoids
    share a neighbourhood of the origin. A relatively
    open part of one plane outside the other would have
    positive mass under one representation and zero mass
    under the other. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom TensorUP ModuleQuotient GrassmannSubspaces GrassmannDimensionInclusion MetricClosedBalls
  HausdorffMeasure MeasureUP MeasureBasic MeasurePushforward MeasureSupport MeasureSupportLaws
  MeasureAlmostUP MeasureAlmostBasic CoveringFamilyUP.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalProjectors
  AllardPlaneCarrier AllardPlaneDiskAtCentre AllardStationaryEllipsoid AllardVarifolds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryPlaneAgreement.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GA := (projection_grassmann R n k).
Local Notation P T := (set_val (T : GA) : Hom E E).
Local Notation F T := [set x : X | P T x = x].
Local Notation H := (@hausdorff_measure R X k).

Lemma allard_5_3_plane_agreement (mu : set X -> \bar R) (S T : GA) (A B : set X) (c d : R) :
  open A -> (A : set X) 0 -> open B -> (B : set X) 0 -> 0 < c ->
  (forall G, G `<=` A -> mu G = (c%:E * H (F S `&` G))%E) ->
  (forall G, G `<=` B -> mu G = (d%:E * H (F T `&` G))%E) -> S = T.
Proof.
move=> open_A A0 open_B B0 c0 mass_A mass_B.
have [r r0 small] := (metricType_numDomainType.nbhs_mdistP (0:X) (A `&` B)).1
  (open_nbhs_nbhs (conj (openI open_A open_B) (conj A0 B0))).
have included : F S `<=` F T.
  move=> x Sx; apply: contrapT=> not_T.
  have Sx_eq : P S x = x := Sx.
  pose a := r/(N x+1).
  have Nx0 := inner_norm_nonnegative IP x.
  have den0 : 0 < N x+1 by lra.
  have a0 : 0 < a by rewrite /a divr_gt0.
  pose y : X := a *: x.
  have near_y : mdist (0:X) y < r.
    rewrite inner_metric_distanceE sub0r inner_normN /y inner_normZ (gtr0_norm a0).
    have factor : a*N x = (r*N x)/(N x+1) by rewrite /a mulrAC.
    by rewrite factor ltr_pdivrMr // mulrDr mulr1 ltrDl.
  have yS : F S y.
    change (P S (a *: x) = a *: x); rewrite linearZ.
    by change (a *: P S x = a *: x); rewrite Sx_eq.
  have ynT : ~ F T y.
    move=> Ty; apply: not_T.
    change (P T (a *: x) = a *: x) in Ty; rewrite linearZ in Ty.
    change (a *: P T x = a *: x) in Ty.
    have same := congr1 (fun v : E => a^-1 *: v) Ty.
    by rewrite !scalerA mulVf ?gt_eqF // !scale1r in same.
  pose G := (A `&` B) `\` F T.
  have open_G : open G := openI (openI open_A open_B)
    (closed_openC (@allard_plane_carrier_closed R n k T)).
  have pos_G := @allard_plane_open_neighbourhood_positive R n k S G y open_G yS (conj (small _ near_y) ynT).
  have empty : F T `&` G = set0 by apply/seteqP; split=> // z [Tz [_ notT]]; exact: notT Tz.
  have zero := mass_B G (fun z hz => hz.1.2).
  rewrite empty (measure_empty (@hausdorff_measure_is_measure R X k)) mule0 in zero.
  have positive : (0 < mu G)%E.
    rewrite (mass_A G (fun z hz => hz.1.1)); apply: mule_gt0 pos_G.
    by rewrite lte_fin.
  by rewrite zero ltxx in positive.
have subspaces : grassmann_val (projector_subspace R n k S) `<=` grassmann_val (projector_subspace R n k T).
  move=> v /projector_subspaceE [x <-]; apply/projector_subspaceE.
  exists (P S x); apply: included.
  exact: orthogonal_projector_idempotent (projection_grassmannP S) x.
have same : projector_subspace R n k S = projector_subspace R n k T.
  apply: grassmann_ext=> v; exact: grassmann_equal_dimension_inclusion subspaces v.
exact: (can_inj (@subspace_projectorK R n k) same).
Qed.

Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (rho : set GB -> \bar R) (r : R).
Local Notation mu := (varifold_weight rho).
Local Notation U := (metric_open_ball (0:X) r).
Local Notation ellipsoid := (@allard_5_3_ellipsoid R n r).
Local Notation plane := (@allard_5_3_affine_plane R n k).
Local Notation good := [set z : GB | plane z 0 /\ exists d : R, 0 < d /\
  forall A, A `<=` ellipsoid z.1 -> mu A = (d%:E * H (plane z `&` A))%E].

Theorem allard_5_3_common_plane : 0 < r -> is_varifold rho -> measure_support mu (0:X) ->
  measure_almost_everywhere_on rho (pi @^-1` U) good ->
  exists T : GA, measure_almost_everywhere_on rho (pi @^-1` U)
    [set z : GB | z.2 = T /\ F T z.1].
Proof.
move=> r0 is_rho support_0 planes.
have measure_rho := varifold_measure is_rho.
have measure_mu := (allard_3_1 is_rho).1.
have U0 : U 0 by change (is_true (mdist (0:X) 0 < r)); rewrite mdistxx.
have positive := (measure_support_positive_neighborhood measure_mu (measure_support_specification mu) (0:X)).1
  support_0 U (metric_open_ball_open (0:X) r) U0.
have [z0 [z0_U [z0_plane [c [c0 formula0]]]]] : exists z : GB, U z.1 /\ good z.
  apply: contrapT=> missing.
  have zero : rho (pi @^-1` U) = 0%E.
    apply: (measure_null_subset measure_rho _ planes)=> z Uz; split=> // hz.
    by apply: missing; exists z.
  by move: positive; rewrite /varifold_weight /measure_pushforward zero ltxx.
exists z0.2.
apply: (measure_null_subset measure_rho _ planes)=> z [z_U bad]; split=> //.
move=> [z_plane [d [d0 formula]]]; apply: bad.
have centre0 := @allard_5_3_ellipsoid_centre R n r z0.1 z0_U.
have centre := @allard_5_3_ellipsoid_centre R n r z.1 z_U.
have repr0 := @allard_5_3_affine_plane_through_origin R n k z0 z0_plane.
have repr := @allard_5_3_affine_plane_through_origin R n k z z_plane.
rewrite repr0 in formula0; rewrite repr in formula.
have same := @allard_5_3_plane_agreement mu z0.2 z.2 (ellipsoid z0.1) (ellipsoid z.1) c d
  (@allard_5_3_ellipsoid_open R n r z0.1) centre0 (@allard_5_3_ellipsoid_open R n r z.1) centre c0 formula0 formula.
split; first exact: esym same.
change ((set_val z0.2 : Hom E E) z.1 = z.1); rewrite same.
by change ((set_val z.2 : Hom E E) (z.1-0) = z.1-0) in z_plane; rewrite subr0 in z_plane.
Qed.

End StationaryPlaneAgreement.
