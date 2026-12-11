(** Federer (1969), 4.1.31, p. 391:
    prove existence of the original
    image orientation. The given inverse
    identifies actual point types; inverse
    differentials make the exterior image
    nonzero. Earlier continuity and tangent
    laws supply every original field clause. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom TensorUP ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity NormDiffeomorphismUP
  NormDiffeomorphismTangent NormClassZeroTopology CurrentMapDifferential
  CurrentMapDifferentialNormContinuity CurrentClassOneCompactPlateau
  InnerNorm InnerMetric InnerNormedTopology InnerExterior
  InnerExteriorPositivity HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanHomOperator ExteriorGrading ExteriorMaps ExteriorNorm
  ExteriorNormNaturality FiniteExteriorPowers AssociatedSubspace
  AssociatedSubspaceIsomorphism SimpleElementary InnerUnitNormalization
  CurrentCoefficientNorms CurrentVectorSpaces FiniteNormEquivalence
  HomeomorphismUP IsotropyGroupTopology TangentConeUP
  SubmanifoldOrientationUP SubmanifoldOrientationBasic
  NormDiffeomorphismActualDifferentialInverse SubmanifoldDiffeomorphismDomain
  EuclideanExteriorFieldContinuity SubmanifoldDiffeomorphismOrientationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports
  numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ImageOrientationExistence.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Vectors := (exterior_power X m).
Local Notation BE := (@exterior_inner_form R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation hE := (@exterior_inner_productP R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation EI := (inner_metric_space hE).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation Op := (@euclidean_operator_norm R n n).
Local Notation hOp := (@euclidean_operator_norm_is_norm R n n).
Variables (U V B : set X) (f g : X -> X).
Hypothesis hD : is_norm_diffeomorphism hNX hNX U V f g 1%N.
Hypothesis hBU : B `<=` U.
Hypothesis hPositive : (0<m)%N.
Variable zeta : set_type (B : set XT) -> VT.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Local Notation C := (f @` B).
Local Notation CT := [the topologicalType of set_type (C : set XT)].
Local Notation Back := (@submanifold_diffeomorphism_inverse_on_image R n U V B f g hD hBU).
Local Notation Df := (@current_map_differential R n n U f).
Local Notation Dg := (@current_map_differential R n n V g).
Local Notation raw := (fun c : CT =>
  exterior_power_map (hom_as_linear (Df (g (set_val c)))) m (zeta (Back c))).
Local Notation chi := (fun c : CT => (EN (raw c))^-1*:raw c).

(** Source for [image_orientation_raw_nonzero]: the
    original inverse differential preserves
    nonzero exterior vectors, supporting
    normalization in 4.1.31, p. 391. *)
Local Lemma image_orientation_raw_nonzero c : raw c != 0.
Proof.
pose x := g (set_val c).
have hx : U x := @hBU _ (set_valP (Back c)).
have hLeft := @norm_diffeomorphism_actual_differential_left_inverse R n U V f g hD x hx.
have hCancel := @exterior_power_mapK R X X (hom_as_linear (Df x))
  (hom_as_linear (Dg (f x))) hLeft m.
apply/eqP=> hZero.
have hValue := congr1 (exterior_power_map (hom_as_linear (Dg (f x))) m) hZero.
rewrite hCancel linear0 in hValue.
exact: (negP (@submanifold_orienting_value_nonzero R h2 n m B zeta hZeta (Back c)))
  (introT eqP hValue).
Qed.

(** Source for [image_orientation_raw_continuous]: the
    all-point differential and the original
    continuous orientation give a continuous
    exterior image on f(B),
    supporting 4.1.31, p. 391. *)
Local Lemma image_orientation_raw_continuous : continuous (fun c : CT => (raw c : VT)).
Proof.
have hBack := @submanifold_diffeomorphism_inverse_on_image_continuous
  R n U V B f g hD hBU.
have hG : continuous (fun c : CT => (g (set_val c) : XT)).
  move=> c; exact: (continuous_comp (hBack c)
    (@set_type_val_continuous XT B (Back c))).
have hDf := @current_class_one_differential_continuous R n n U f
  (norm_diffeomorphism_forward_class hD).
have hDfComposite : continuous (fun c : CT =>
    (Df (g (set_val c)) : real_norm_metric_space hOp)).
  move=> c; exact: (continuous_comp (hG c)
    (@norm_class_zero_continuous_at R X (Hom X X) NX Op hNX hOp
      U Df (g (set_val c)) hDf (@hBU _ (set_valP (Back c))))).
have hXi : continuous (fun c : CT => (zeta (Back c) : VT)).
  move=> c; exact (@continuous_comp CT [the topologicalType of set_type (B : set XT)]
    VT Back zeta c (hBack c) (@submanifold_orienting_continuous R h2 n m B zeta hZeta (Back c))).
exact: (@euclidean_exterior_field_mass_continuous R h2 n m CT
  (fun c => Df (g (set_val c))) (fun c => zeta (Back c)) hDfComposite hXi).
Qed.

(** Source for [image_orientation_normalized_continuous]:
    normalizing the original exterior image
    is continuous because no actual
    image value is zero, as
    required in 4.1.31, p. 391. *)
Local Lemma image_orientation_normalized_continuous :
  continuous (fun c : CT => (chi c : VT)).
Proof.
have [d [e he]] := @current_vector_finite_basis R h2 n m.
pose hIdentity := @finite_norm_inner_homeomorphism R Vectors BE hE d e he
  (@current_vector_mass R h2 n m) (@current_vector_mass_real_norm R h2 n m).
have hFromMass : continuous (fun v : VT => (v : EI)) :=
  homeomorphism_inverse_continuous hIdentity.
have hToMass : continuous (fun v : EI => (v : VT)) :=
  homeomorphism_continuous hIdentity.
have hRawInner : continuous (fun c : CT => (raw c : EI)).
  move=> c; exact (@continuous_comp CT VT EI (fun c : CT => (raw c : VT))
    (fun v : VT => (v : EI)) c (@image_orientation_raw_continuous c)
    (@hFromMass (raw c))).
have hNorm : continuous (fun v : EI => (EN v : R^o)).
  have -> : (fun v : EI => (EN v : R^o))=(fun v : EI => `|v|).
    apply: funext=> v; exact: esym (inner_norm_topologyE v).
  exact: norm_continuous.
move=> c.
have hNormNonzero : EN (raw c)!=0 by rewrite exterior_norm_eq0; exact: image_orientation_raw_nonzero.
have hNormalize : {for (raw c : EI), continuous
    (fun v : EI => (inner_unit_normalization hE v : EI))}.
  apply: continuousZ; last by move=> O hO; exact hO.
  exact: (continuousV hNormNonzero (@hNorm (raw c))).
have hNormalized := @continuous_comp CT EI EI (fun c : CT => (raw c : EI))
  (fun v : EI => (inner_unit_normalization hE v : EI)) c (@hRawInner c) hNormalize.
exact (@continuous_comp CT EI VT (fun c : CT => (chi c : EI))
  (fun v : EI => (v : VT)) c hNormalized (@hToMass (chi c))).
Qed.

(** Source for [image_orientation_tangent]: the
    original associated plane of chi
    is the actual tangent plane
    of f(B), by the preceding
    diffeomorphism tangent theorem and exterior
    functoriality, 4.1.31, p. 391. *)
Local Lemma image_orientation_tangent c :
  norm_tangent_cone NX C (set_val c)=[set v | FedererSimple.T (chi c) v].
Proof.
pose x := g (set_val c).
have hx : U x := @hBU _ (set_valP (Back c)).
have hCInV := @submanifold_diffeomorphism_image_in_domain R n U V B f g hD hBU
  _ (set_valP c).
have hFBack : f x=set_val c := @norm_diffeomorphism_right_inverse R X X NX NX
  hNX hNX U V f g 1%N hD _ hCInV.
have hClass := (@norm_class_firstP R X X NX NX hNX hNX U f).1
  (norm_diffeomorphism_forward_class hD).
have hActual := @current_class_one_map_differential_actual R n n U f hClass x hx.
have hCone := @norm_diffeomorphism_tangent_image R X X NX NX hNX hNX
  U B V f g 1%N x (Df x) (leqnn 1) hD hx hActual.
have hIntersection : B `&` U=B.
  apply/seteqP; split=> a ha; first exact ha.1.
  exact: (conj ha (@hBU a ha)).
rewrite hIntersection hFBack in hCone.
have hLeft := @norm_diffeomorphism_actual_differential_left_inverse R n U V f g hD x hx.
have hRight := @norm_diffeomorphism_actual_differential_right_inverse R n U V f g hD x hx.
have hNormNonzero : EN (raw c)!=0 by rewrite exterior_norm_eq0; exact: image_orientation_raw_nonzero.
have hScale : (EN (raw c))^-1!=0 by rewrite invr_eq0.
rewrite -hCone (submanifold_orienting_tangent hZeta (Back c)).
apply: funext=> v; apply: propext; split.
- move=> [u hu hUV].
  apply: (@associated_scale_nonzero R X m (raw c) _ hScale v).2.
  apply: (@associated_subspace_isomorphism R X X (hom_as_linear (Df x))
    (hom_as_linear (Dg (f x))) m (zeta (Back c)) hLeft hRight v).2.
  rewrite -hUV.
  change (FedererSimple.T (zeta (Back c)) (Dg (f x) (Df x u))).
  by rewrite hLeft.
- move=> hV.
  have hRaw := (@associated_scale_nonzero R X m (raw c) _ hScale v).1 hV.
  have hOriginal := (@associated_subspace_isomorphism R X X (hom_as_linear (Df x))
    (hom_as_linear (Dg (f x))) m (zeta (Back c)) hLeft hRight v).1 hRaw.
  exists (Dg (f x) v); first exact hOriginal.
  exact: hRight.
Qed.

(** Source for [submanifold_diffeomorphism_orientation_exists]:
    the orienting chi on f(B)
    in 4.1.31, p. 391,
    with every original pointwise value.
    No mass or Hausdorff finiteness
    premise is needed for this
    geometric field existence assertion. *)
Theorem submanifold_diffeomorphism_orientation_exists :
  exists chi : CT -> VT,
    @is_submanifold_diffeomorphism_orientation R h2 n m U B f zeta chi.
Proof.
exists chi; constructor.
- constructor.
  + exact: image_orientation_normalized_continuous.
  + move=> c; apply (@simple_scale R X m (raw c) (EN (raw c))^-1 hPositive).
    exact (@exterior_power_map_simple R X X (hom_as_linear (Df (g (set_val c))))
      m (zeta (Back c)) (@submanifold_orienting_simple R h2 n m B zeta hZeta (Back c))).
  + move=> c; apply: (@inner_unit_normalization_norm R Vectors BE hE).
    rewrite lt_neqAle eq_sym exterior_norm_eq0 (image_orientation_raw_nonzero c).
    exact: exterior_norm_nonnegative.
  + exact: image_orientation_tangent.
- move=> b c hFC.
  have hPoint : Back c=b.
    apply: val_inj.
    change (g (set_val c)=set_val b).
    rewrite -hFC; exact: (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX
      U V f g 1%N hD _ (@hBU _ (set_valP b))).
  have hBase : g (set_val c)=set_val b := congr1 set_val hPoint.
  by rewrite hPoint hBase.
Qed.
End ImageOrientationExistence.
