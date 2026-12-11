(** Federer (1969), 4.3.17(1), p. 457. The complete affine
    plane model is its original oriented Hausdorff current,
    with the actual constant unit field from 4.1.31. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear ModuleQuotient GrassmannAbbreviations
  GrassmannSubspaces EuclideanInnerProduct FiniteCoordinates RealNormUP
  NormMetric NormDifferentialUP NormOpenDomainLaws NormDiffeomorphismUP
  NormTranslationDiffeomorphism InnerNorm InnerMetric InnerOwnNormTopology
  HilbertFormCompactness ExteriorGrading FiniteExteriorPowers ExteriorMaps
  ExteriorNorm EuclideanLinearJacobian FiniteSourceLinearRank
  FiniteNormLinearRangeClosed TangentConeUP TangentConeTranslation
  TangentClosedSubspace LinearPlaneSubmanifold
  NormDiffeomorphismSubmanifoldImage
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP
  CurrentSpaces CurrentCoefficientNorms CurrentDensityAction MeasureUP
  MeasureRestriction OpenSubspaceMeasure MeasureIntegralGraphEquivalence
  MeasureIntegralUP SummableRealFunctionUP InjectivePushforwardIntegral
  CovariantMeasureImage SubspaceBorelRegularMeasure AlternatingPairing
  HausdorffMeasure CurrentTangentAffineModel CurrentTangentAffineJacobianAction
  CurrentTangentLinearOrientation
  SubspaceSums.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentAffineOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i :=
  (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation IT i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation H := (@hausdorff_measure R (XT n) m).
Local Notation hV := (@current_vector_mass_real_norm R h2 n m).
Variables (i : Hom (X m) (X n)) (k : Hom (X n) (X m)).
Hypothesis hi : cancel i k.
Variable b : X n.
Local Notation L := (range_subspace (hom_as_linear i)).
Local Notation f := (fun x : X m => b + i x).
Local Notation U := (f @` (Full m)).
Local Notation UT := [the topologicalType of set_type (U : set (XT n))].
Local Notation xi := ((@euclidean_linear_jacobian R m n m i)^-1 *:
  exterior_power_map (hom_as_linear i) m
    (e_lambda (@coordinate_basis R m) (ord_tuple m))).
Local Notation S := (@current_tangent_affine_model R h2 n m i k hi b).

(** Source for [current_tangent_affine_plane_submanifold]:
    The affine model is a class-one submanifold in the planar case of
    4.3.17(1), p. 457. *)
Lemma current_tangent_affine_plane_submanifold :
  @is_euclidean_submanifold R n m 1 U.
Proof.
have hRank := @finite_source_injective_linear_rank R (X m) (X n) i m
  (@coordinate_basis R m) (@coordinate_basisP R m) (can_inj hi).
pose J := @GrassmannSubspace R (X n) m L hRank.
pose F (x : X n) := x - -b.
pose G (x : X n) := x + -b.
have e : F @` (grassmann_val J) = U.
  apply/seteqP; split=> y.
  - move=> [x [u hu] <-]; exists u; first exact I.
    by rewrite /F opprK -hu addrC.
  move=> [x _ <-]; exists (i x); first by exists x.
  by rewrite /F opprK addrC.
rewrite -e.
exact: (@norm_diffeomorphism_submanifold_image R n m (Full n) (Full n)
  (grassmann_val J) F G (@norm_translation_diffeomorphism R (X n) (NX n)
    (hNX n) (-b) 1) (subsetT _) (@linear_plane_submanifold R n m 1 J)).
Qed.

(** Source for [current_tangent_affine_plane_tangent]:
    The tangent space of the affine model on p. 457 is the range of its
    linear chart, by 3.1.19. *)
Lemma current_tangent_affine_plane_tangent (u : UT) :
  norm_tangent_cone (NX n) U (set_val u) = [set z : X n | L z].
Proof.
have [x _ hx] := set_valP u.
change (b + i x = set_val u) in hx.
have e : [set y : X n | U (set_val u + y)] = [set y : X n | L y].
  apply/seteqP; split=> y.
  - move=> [z _ hz]; exists (z-x).
    change (y = i (z-x)); symmetry.
    rewrite (linB (hom_linear i)).
    change (b + i z = set_val u + y) in hz.
    rewrite -hx in hz.
    have hCancel t : -b + (b+t) = t by rewrite addrA addNr add0r.
    have he := congr1 (fun t => -b+t) hz.
    rewrite /= -[b + i x + y]addrA !hCancel in he.
    by rewrite he (addrC (i x)) addrK.
  move=> [z hz]; exists (x+z); first exact I.
  change (y = i z) in hz.
  change (b + i (x+z) = set_val u + y).
  by rewrite (linD (hom_linear i)) addrA hx -hz.
rewrite -norm_tangent_source_translation e.
have hCl := @finite_norm_linear_range_closed R (X m) (X n) (NX n) (hNX n)
  n (@coordinate_basis R n) (@coordinate_basisP R n) i.
have eL : range i = (L : set (XT n)).
  apply/seteqP; split=> y.
  - move=> [z _ hz]; exists z; exact: esym hz.
  move=> [z hz]; exists z; first exact I.
  exact: esym hz.
rewrite eL in hCl.
exact: (@norm_tangent_closed_subspace R (X n) (NX n) (hNX n) L 0
  hCl (subspace_zero L)).
Qed.

(** Source for [current_tangent_affine_plane_orientation]:
    The constant unit orientation of the plane used in 4.3.17(1), p. 457, is
    induced by its injective chart. *)
Theorem current_tangent_affine_plane_orientation (hm : (0 < m)%N) :
  @is_submanifold_orienting_field R h2 n m U
    (fun _ : UT => (xi : real_norm_metric_space hV)).
Proof.
have [hs [hn hSpan]] := @current_tangent_linear_orienting_vector R h2 n m i
  (can_inj hi) hm.
constructor.
- exact: (@cst_continuous UT (real_norm_metric_space hV) xi).
- by move=> u.
- by move=> u.
move=> u; rewrite current_tangent_affine_plane_tangent.
apply/seteqP; split=> x hx.
- apply: (hSpan x).2; have [y hy] := hx; exists y; exact: esym hy.
have [y hy] := (hSpan x).1 hx.
exists y; exact: esym hy.
Qed.

(** Source for [current_tangent_affine_plane_orientation_action]:
    The original 4.1.31 integral over the affine plane equals the ordinary
    proper pushforward of the fundamental current. This supports Federer
    4.3.17(1), pp. 457–458. *)
Theorem current_tangent_affine_plane_orientation_action (hmn : (m <= n)%N) :
  @is_submanifold_orientation_current R h2 n m (Full n) (hFull n) U
    (fun _ : UT => (xi : real_norm_metric_space hV)) S.
Proof.
move=> phi.
pose A := @open_subspace_measure R (XT n) U H.
pose F (x : X n) := pairing xi
  (@current_test_value R h2 n (Full n) (hFull n) m phi x).
pose e := @current_value R h2 n (Full n) (hFull n) m S phi.
have hm := @subspace_image_measure_laws R (XT n) U H
  (@hausdorff_measure_is_measure R (XT n) m).
have eH : H = @hausdorff_measure R (IT n) m.
  apply: funext=> B; exact: inner_own_norm_hausdorff.
have hI := @current_tangent_affine_jacobian_action R h2 n m i b k hi hmn phi.
rewrite -eH -(@open_subspace_measure_pushforward R (XT n) U H) in hI.
have hInj : injective (@set_val (XT n) U) by move=> x y; exact: val_inj.
have h := (@injective_pushforward_integral_iff R UT (XT n) A hm
  set_val (real_total_integrand F) hInj e%:E).2 hI.
apply: (measure_integral_graph_equivalent _ h) => x r.
by rewrite precompose_total_integrand_graph real_total_integrand_graph.
Qed.
End CurrentTangentAffineOrientation.
