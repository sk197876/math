(** OpenAI (2026), Lemma 2.3(1)–(2), blueprint lt:jacobian.
    Jacobian of the nearest point projection along an arbitrary plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNearestUP HilbertFormCompactness RealNormUP
  NormDifferentialUP NormClassOneUP NormRegularity NormMetric NormMetricScaleContinuity
  MetricSubsetBackground EuclideanBundleUP EuclideanBlockLinearMaps EuclideanSubmanifoldUP
  TangentConeUP NormalConeUP FiniteCoordinates NormFiniteLinearBound NormClassZeroComposition
  NormClassOneFiniteAssembly NormRegularityOperations NormBoundedLinearTopology.
From Federer1959 Require Import NearestPointDisplacements NearestPointNormal NearestPointContinuity
  NearestPointNormalGraph.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightNormalGraphClass
  ShapeOperatorContraction NormalBundleAddition.
From Federer Require Import EuclideanHomOperator NormDifferentialLocal
  PartialFunctionUP CriticalRelativeDifferentialLaws TangentConeBasic
  TangentOpenDomain TangentDifferentialImage HomSpaceTopology InnerProductUP
  InnerProductLaws HomOperatorNorm.
From Allard Require Import AllardFiniteTangentProjector AllardFiniteTangentProjectorClass
  AllardFiniteMeanCurvature AllardOrthogonalProjectors AllardGrassmann.
From MK2 Require Import HeightNearestClass HeightNearestIdentity HeightNearestCalculus
  HeightCurvatureSecondForm HeightShapeOperator HeightShapePairing HeightCurvatureBound.
From OpenAI2026aer Require Import ShapeTrace ShapeInverse.
From OpenAI2026aer Require Import NearestTube.

From OpenAI2026aer Require Import RadialProjection TiltBlock JacobianBounds NearestDifferential.
From Federer Require Import EuclideanLinearJacobian EuclideanLinearMaps ExteriorDeterminant TraceDefinition InnerCauchy.
From Allard Require Import AllardHomInnerProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeJacobian.
Variables (R : realType) (n m : nat).
Local Notation V := (R_n R n).
Local Notation Z := (R_n R (n+n)).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation X := (inner_metric_space hB).
Local Notation XZ := (inner_metric_space (@euclidean_inner_productP R (n+n))).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (n+n))).
Local Notation GZ := (inner_norm_real_norm (@euclidean_inner_productP R (n+n))).
Local Notation pi := (@federer1959_nearest_point R n).
Local Notation Unp := (@federer1959_unp R n).
Local Notation H := (Hom V V).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation Nor M z := (inner_normal_cone N B M z).
Local Notation sf := (@mk2_second_fundamental_form_norm R n).

Variables (S U : set X) (k : R).
Local Notation C := (closure S).
Local Notation p := (pi C).
Local Notation g := (@federer1959_nearest_normal_graph R n C).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation dt := (@mk2_height_tangent_projector_differential R n m S).
Local Notation Id := (hom_of_linear (linear_id V)).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Local Notation surface := (aer_tube_manifold tube).
Variable q : V.
Hypothesis uq : U q.
Local Notation y := (p q).
Local Notation z := (q-p q).
Local Notation sy := (aer_tube_range tube uq).
Local Notation plane := (@aer_tangent_plane R n m S y surface sy).
Variable D : H.
Hypothesis diff : has_norm_differential N N U p q D.
Variables (b : V -> V -> V) (h : V).
Hypotheses (form : @is_local_second_fundamental_form R n S y b)
  (mean : @allard_is_finite_mean_curvature R n m S y h)
  (mn : (m <= n)%N).
Variable T : projection_grassmann R n m.
Local Notation J := (euclidean_linear_jacobian m (hom_comp D (set_val T : H))).
Local Notation e := (aer_tilt plane T).
Local Notation F := (aer_tilt_operator plane T).
Local Notation c := (fine (sf (Tan S y) b)).
Local Notation K := ((2:R)^+m).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) (@coordinate_basisP R n)).
Local Notation detL L := (@euclidean_det R n (hom_as_linear L)).

(** Source for [aer_tube_jacobian]: blueprint lt:jacobian,
    item:lt:jac:formula and item:lt:jac:signed. The pairing with
    the second fundamental form specifies the shape operator A. *)
Theorem aer_tube_jacobian :
  [ /\ exists A : H,
      (forall v w, B (A v) w = B (b (tau y v) (tau y w)) z) /\
      J = Num.sqrt (detL (Id-F)) / detL (Id-A),
    0 <= J <= K,
    `|J-1| <= K * (e + (N h*N z + K*(c^+2*(N z)^+2))) &
    2*(1-J)-e <= tr (hom_comp F F) + 2*K*(N h*N z + K*(c^+2*(N z)^+2)) ].
Proof.
have [A [L [toS fixed sym pair [curvature small inv _ formula]]]] :=
  @aer_nearest_differential R n m S U k tube q uq D diff b form.
have trace := @aer_shape_trace R n m S y surface sy b h form mean A z fixed pair.
have norm : `|tr A| <= N h*N z by rewrite trace; exact: inner_cauchy.
have [value lo abs signed] := @aer_jacobian_bounds R n m plane A toS fixed sym small mn
  L inv T (N h) (N z) c norm curvature.
rewrite formula; split=> //.
by exists A.
Qed.
(** Source for [aer_tube_mean_bound]: blueprint lt:new-projection-field,
    item:lt:pf:A. The bound also treats the case of zero curvature. *)
Lemma aer_tube_mean_bound : N h <= m%:R * c.
Proof.
have [_ norm] := @aer_tube_form_norm R n m S U k tube q uq b form.
apply: (@aer_mean_norm R n m S y surface sy b h form mean c)=> v tangent unit.
rewrite -lee_fin -norm; apply: ereal_sup_ubound; right.
by exists v,v.
Qed.

(** Source for [aer_flat_curvature_zero]: blueprint st:flat.
    The second fundamental form is tested only on tangent vectors. *)
Lemma aer_flat_curvature_zero :
  (forall v w, Tan S y v -> Tan S y w -> b v w = 0) -> c = 0.
Proof.
move=> flat.
have [/andP [c0 _] norm] := @aer_tube_form_norm R n m S U k tube q uq b form.
apply/eqP; rewrite eq_le c0 andbT -lee_fin -norm.
apply: ge_ereal_sup=> _ [->|[v [w [tv [tw [_ [_ ->]]]]]]]; first exact: lexx.
by rewrite (flat _ _ tv tw) inner_norm0.
Qed.

(** Source for [aer_reference_weight]: blueprint st:curved,
    eq:st:lambda. The parameter t is the Hilbert–Schmidt norm of
    the normal derivative of mean curvature. The choice of the
    curved case persists when the reference is restricted. *)
Definition aer_reference_weight (curved : bool) (t : R) :=
  if curved then (N z)^+2 + (N h)^+2 + t^+2 else 0.

(** Source for [aer_tube_jacobian_uniform]: blueprint lt:jacobian,
    item:lt:jac:formula and item:lt:jac:signed, last inequalities. *)
Theorem aer_tube_jacobian_uniform (curved : bool) (t : R) :
  (curved = false -> forall v w, Tan S y v -> Tan S y w -> b v w = 0) ->
  [ /\ 0 <= J <= K,
    `|J-1| <= K*(1+K*k^+2)*(e+aer_reference_weight curved t) &
    2*(1-J)-e <= e^+2 + (K+2*K^+2*k^+2)*((N z)^+2+(N h)^+2) ].
Proof.
move=> flat.
have [bounds _] := @aer_tube_form_norm R n m S U k tube q uq b form.
have [A [L [toS fixed sym pair [curvature small inv _ formula]]]] :=
  @aer_nearest_differential R n m S U k tube q uq D diff b form.
have trace := @aer_shape_trace R n m S y surface sy b h form mean A z fixed pair.
have norm : `|tr A| <= N h*N z by rewrite trace; exact: inner_cauchy.
rewrite formula.
apply: (@aer_jacobian_uniform R n m plane A toS fixed sym small mn L inv T
  (N h) (N z) c k (aer_reference_weight curved t) norm curvature bounds).
- rewrite /aer_reference_weight; case: curved flat=> _; last exact: lexx.
  exact: addr_ge0 (addr_ge0 (sqr_ge0 _) (sqr_ge0 _)) (sqr_ge0 _).
- rewrite /aer_reference_weight; case: curved flat=> flat.
  + have young := sqr_ge0 (N h-N z); have t0 := sqr_ge0 t; by lra.
  have m0 := aer_tube_mean_bound.
  rewrite (aer_flat_curvature_zero (flat erefl)) mulr0 in m0.
  have h0 := inner_norm_nonnegative hB h.
  have zero : N h = 0 by apply/eqP; rewrite eq_le h0 m0.
  by rewrite zero mulr0 mul0r.
rewrite /aer_reference_weight; case: curved flat=> flat.
- move: bounds=> /andP [c0 ck].
  apply: ler_pM (sqr_ge0 _) (sqr_ge0 _) _ _.
  + by rewrite (ler_sqr c0 (le_trans c0 ck)).
  by rewrite -addrA lerDl addr_ge0 ?sqr_ge0.
by rewrite (aer_flat_curvature_zero (flat erefl)) expr0n /= mul0r mulr0.
Qed.
End TubeJacobian.
