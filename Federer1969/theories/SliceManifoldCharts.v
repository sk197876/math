(** Federer (1969), 4.3.13, p. 452: compact neighbourhoods in
    the original manifold coordinates carry one orientation sign.
    The auxiliary Lipschitz extensions are those of 4.1.31,
    pp. 389–390. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormClassOneRestriction NormClassOneFiniteAssembly
  NormClassHigherDerivative NormRegularity NormRegularityOperations NormCoordinateSystemUP NormOpenDomainLaws
  InnerNorm InnerMetric InnerNormedTopology InnerConvex InnerNormTopologyAdapters
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms EuclideanSubmanifoldUP SubmanifoldOrientationUP
  EuclideanDifferentialOrientationContinuity SubmanifoldCompactChartUP
  SubmanifoldCompactChartExistence SubmanifoldChartOrientationSign
  NormConvexConnected NormLinearDomainLaws NormBoundedLinearTopology MetricClosedBalls MetricSubsetBackground LipschitzUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldCharts.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables D n : nat.
Local Notation X := (R_n R D).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R D)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R D)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R D)).
Local Notation YI := (inner_metric_space (@euclidean_inner_productP R n)).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable P : BT -> real_norm_metric_space (@current_vector_mass_real_norm R h2 D n).

(** Source for [slice_manifold_chart]: the original coordinate
    system of Federer 3.1.19(4), p. 231, in the precompact form of
    4.1.31, pp. 389–390. The derivative of the inverse specifies
    its sign relative to P in 4.3.13, p. 452. *)
Record slice_manifold_chart : Type := {
  slice_manifold_chart_neighbourhood : set X;
  slice_manifold_chart_parameter : set Y;
  slice_manifold_chart_forward : X -> Y;
  slice_manifold_chart_backward : Y -> X;
  slice_manifold_chart_differential : Y -> Hom Y X;
  slice_manifold_chart_sign : R;
  slice_manifold_chart_neighbourhood_open : @open XT slice_manifold_chart_neighbourhood;
  slice_manifold_chart_parameter_open : @open YT slice_manifold_chart_parameter;
  slice_manifold_chart_forward_lipschitz : @is_metric_lipschitz R XI YI setT slice_manifold_chart_forward;
  slice_manifold_chart_backward_lipschitz : @is_metric_lipschitz R YI XI setT slice_manifold_chart_backward;
  slice_manifold_chart_forward_class : norm_class_one NX NY
    slice_manifold_chart_neighbourhood slice_manifold_chart_forward;
  slice_manifold_chart_backward_field : is_norm_class_one_field NY NX
    slice_manifold_chart_parameter slice_manifold_chart_backward slice_manifold_chart_differential;
  slice_manifold_chart_forward_range : forall x, slice_manifold_chart_neighbourhood x ->
    slice_manifold_chart_parameter (slice_manifold_chart_forward x);
  slice_manifold_chart_backward_image :
    slice_manifold_chart_backward @` slice_manifold_chart_parameter = B `&` slice_manifold_chart_neighbourhood;
  slice_manifold_chart_cancel : forall u, slice_manifold_chart_parameter u ->
    slice_manifold_chart_forward (slice_manifold_chart_backward u) = u;
  slice_manifold_chart_differential_injective : forall u, slice_manifold_chart_parameter u ->
    injective (slice_manifold_chart_differential u);
  slice_manifold_chart_sign_unit : slice_manifold_chart_sign = 1 \/ slice_manifold_chart_sign = -1;
  slice_manifold_chart_orientation : forall u, slice_manifold_chart_parameter u ->
    forall b : BT, set_val b = slice_manifold_chart_backward u ->
    P b = slice_manifold_chart_sign *: euclidean_differential_orientation (slice_manifold_chart_differential u)
}.

(** Source for [slice_manifold_chart_exists]: the charts in Federer
    4.3.13, p. 452, from 3.1.19(4), p. 231, and the compact chart
    and constant orientation sign used in 4.1.31, pp. 389–390. *)
Theorem slice_manifold_chart_exists :
  @is_euclidean_submanifold R D n 1 B -> @is_submanifold_orienting_field R h2 D n B P ->
  forall b, B b -> exists C : slice_manifold_chart, slice_manifold_chart_neighbourhood C b.
Proof.
move=> hB hP b hb.
pose Full := fun _ : X => True.
pose hFull := fun (x : X) (_ : Full x) => @norm_full_domain_interior R X NX x.
have [T0 [V0 [phi [psi [T [Z [c [rho [Phi [Psi hPatch]]]]]]]]]] :=
  @submanifold_compact_coordinate_patch_exists R D n Full hFull B (fun _ _ => Logic.I) hB b hb.
pose V : set YI := [set u | @mdist R YI c u < rho].
pose A := @metric_closed_ball R YI c rho.
have hCoordinate := compact_coordinate_original_chart hPatch.
have hT : @open XT T := (@inner_norm_openP R X (@euclidean_inner_product R D)
  (@euclidean_inner_productP R D) T).1 (compact_coordinate_target_open hPatch).
have hV : @open YT V := (@inner_norm_openP R Y (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) V).1 (@metric_open_ball_open R YI c rho).
have hVFormula : V = [set u | NY (u - c) < rho].
  apply: funext=> u; apply: propext.
  change ((@mdist R YI c u < rho) <-> (NY (u - c) < rho)).
  by rewrite inner_metric_distanceE (real_seminorm_subtract hNY.1).
have hConvex : is_inner_convex V.
  rewrite hVFormula; exact: (@norm_open_ball_convex R Y NY hNY c rho).
have hConn := @norm_inner_convex_connected R Y NY hNY V hConvex.
have hVA : V `<=` A by move=> u hu; exact: ltW hu.
have hVV0 : V `<=` V0.
  move=> u hu; exact: (compact_coordinate_source_subset hPatch
    (compact_coordinate_source_compact_inside hPatch (hVA u hu))).
have [Dpsi [hDpsi [hInjective [s [hs hOrientation]]]]] :=
  @submanifold_chart_orientation_sign R h2 D n B T0 V0 V phi psi hCoordinate hVV0 P hP hV hConn.
have hPhiAgree x : T x -> phi x = Phi x.
  by move=> hx; symmetry; exact: (compact_coordinate_forward_extension_agreement hPatch hx).
have hPsiAgree u : V u -> psi u = Psi u.
  by move=> hu; symmetry; exact: (compact_coordinate_inverse_extension_agreement hPatch (hVA u hu)).
have hPhiClass : norm_class_one NX NY T Phi.
  apply: (@norm_class_one_domain_agreement R X Y NX NY hNX hNY T phi Phi hPhiAgree).
  apply: (@norm_class_firstP R X Y NX NY hNX hNY T phi).1.
  apply: (@norm_class_open_restriction R X Y NX NY hNX hNY T0 T phi 1%N
    (compact_coordinate_target_subset hPatch) _ (norm_coordinate_class_forward hCoordinate)).
  move=> x hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX T x).2.
  exact: (open_nbhs_nbhs (conj hT hx)).
have hVIn u : V u -> norm_domain_interior NY V u.
  move=> hu; apply: (@norm_domain_interior_neighbourhood R Y NY hNY V u).2.
  exact: (open_nbhs_nbhs (conj hV hu)).
have hPsiV := @norm_class_one_field_open_restriction R Y X NY NX V0 V psi Dpsi hVV0 hVIn hDpsi.
have hPsiField : is_norm_class_one_field NY NX V Psi Dpsi.
  constructor.
  - exact: (norm_class_zero_domain_agreement hPsiAgree (norm_class_one_zero hPsiV)).
  - move=> u hu; exact: (@norm_differential_domain_agreement R Y X NY NX hNY V psi Psi u
      (Dpsi u) hPsiAgree (@norm_class_one_differential R Y X NY NX V psi Dpsi hPsiV u hu)).
  - exact: norm_class_one_continuity hPsiV.
have hForward x : T x -> V (Phi x).
  move=> hx; rewrite -(hPhiAgree x hx).
  exact: (@compact_coordinate_forward_image R D n Full B b T0 V0 phi psi T Z c rho Phi Psi hPatch x hx).
have hImage : Psi @` V = B `&` T.
  rewrite -(compact_coordinate_patch_image hPatch); apply/seteqP; split=> x [u hu <-].
  - by exists u; last exact: hPsiAgree u hu.
  - by exists u; last exact: esym (hPsiAgree u hu).
have hCancel u : V u -> Phi (Psi u) = u.
  move=> hu; have hIn : (Psi @` V) (Psi u) by exists u.
  have huT : T (Psi u) by rewrite hImage in hIn; exact: hIn.2.
  by rewrite -(hPhiAgree _ huT) -(hPsiAgree u hu) (norm_coordinate_cancel hCoordinate (hVV0 u hu)).
have hValue u : V u -> forall a : BT, set_val a = Psi u ->
    P a = s *: euclidean_differential_orientation (Dpsi u).
  move=> hu a ha.
  pose p : metric_subset (V : set YT) := exist _ u (mem_set hu).
  have haP : @submanifold_chart_manifold_point R D n B T0 V0 V phi psi hCoordinate hVV0 p = a.
    apply: val_inj; change (psi u = set_val a).
    by rewrite ha (hPsiAgree u hu).
  by move: (hOrientation p); rewrite haP.
exists {| slice_manifold_chart_neighbourhood := T;
          slice_manifold_chart_parameter := V;
          slice_manifold_chart_forward := Phi;
          slice_manifold_chart_backward := Psi;
          slice_manifold_chart_differential := Dpsi;
          slice_manifold_chart_sign := s;
          slice_manifold_chart_neighbourhood_open := hT;
          slice_manifold_chart_parameter_open := hV;
          slice_manifold_chart_forward_lipschitz := compact_coordinate_forward_extension_lipschitz hPatch;
          slice_manifold_chart_backward_lipschitz := compact_coordinate_inverse_extension_lipschitz hPatch;
          slice_manifold_chart_forward_class := hPhiClass;
          slice_manifold_chart_backward_field := hPsiField;
          slice_manifold_chart_forward_range := hForward;
          slice_manifold_chart_backward_image := hImage;
          slice_manifold_chart_cancel := hCancel;
          slice_manifold_chart_differential_injective := fun u hu => hInjective u (hVV0 u hu);
          slice_manifold_chart_sign_unit := hs;
          slice_manifold_chart_orientation := hValue |}.
exact: (compact_coordinate_base hPatch).
Qed.
End SliceManifoldCharts.

Arguments slice_manifold_chart_forward_range {R h2 D n B P} s {x} _.
Arguments slice_manifold_chart_cancel {R h2 D n B P} s {u} _.
Arguments slice_manifold_chart_differential_injective {R h2 D n B P} s {u} _.
Arguments slice_manifold_chart_orientation {R h2 D n B P} s {u} _ b _.
