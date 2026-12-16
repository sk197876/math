(** OpenAI (2026), Lemmas 2.2–2.3, blueprint lt:new-projection-field.
    Trace of a shape operator and norm of the mean curvature. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerProductLaws Bilinear Hom HomInner
  MetricSubsetBackground InnerMetric HilbertFormCompactness HomNormBound InnerNorm InnerCauchy OrthonormalFamilies.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import TensorUP HomSpaceTopology TraceDefinition TraceCyclic
  AdjointUP Adjoint HomInnerCoordinates HomInnerTrace EuclideanHomOperator.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum.
From Federer Require Import EuclideanSubmanifoldUP TangentConeUP NormalConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import RealNormUP InnerNormInequalities.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShapeTrace.
Variables (R : realType) (n m : nat).
Local Notation V := (R_n R n).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm hB).
Local Notation P T := (set_val (T : G) : Hom V V).
Local Notation H := (Hom V V).
Local Notation IP := (hom_inner hB hB basis).
Local Notation hIP := (hom_inner_productP hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation perp T := (Id - P T).
Variables (M : set V) (y : V).
Local Notation tau := (@allard_finite_tangent_projector R n m M y).
Local Notation Tan := (norm_tangent_cone N M y).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 M) (my : M y).

(** Source for [aer_tangent_plane]: blueprint st:manifold.
    Regard the tangent projector as a point of Allard's Grassmannian. *)
Definition aer_tangent_plane : G :=
  projection_grassmann_of
    (@allard_finite_tangent_projector_rank R n m M 2%N y isT surface my).

(** Source for [aer_tangent_planeE]: blueprint st:manifold.
    The underlying endomorphism is Allard's tangent projector. *)
Lemma aer_tangent_planeE : P aer_tangent_plane = tau.
Proof. exact: projection_grassmann_ofE. Qed.

(** Source for [aer_tangent_frame]: blueprint lt:new-projection-field,
    item:lt:pf:A. The chosen frame consists of unit tangent vectors. *)
Lemma aer_tangent_frame : exists u : 'I_m -> V,
  [ /\ orthonormal_family B u, tau = frame_projector hB u,
    forall i, tau (u i) = u i, forall i, Tan (u i) &
    forall i, N (u i) = 1 ].
Proof.
have [u [orth frame]] := projection_grassmann_frame aer_tangent_plane.
rewrite aer_tangent_planeE in frame.
have fixu i : tau (u i) = u i.
  rewrite frame frame_projectorE (bigD1 i) //= orth eqxx /= scale1r.
  rewrite big1 ?addr0 // => j ne; by rewrite orth eq_sym (negbTE ne) scale0r.
have [_ [W [eqn [image _]]]] :=
  @allard_finite_tangent_projector_specification R n m M 2%N y isT surface my.
exists u; split=> // i.
- by rewrite -(fixu i) eqn; exact: image.
by apply: inner_norm_value; rewrite ?ler01 // orth eqxx expr1n.
Qed.

Variables (b : V -> V -> V) (h : V).
Hypotheses (form : @is_local_second_fundamental_form R n M y b)
  (mean : @allard_is_finite_mean_curvature R n m M y h).

(** Source for [aer_mean_trace]: blueprint lt:new-projection-field,
    eq:lt:pf:mean, by Allard (1972), 2.5(2)–(3), p. 423. *)
Lemma aer_mean_trace (u : 'I_m -> V) :
  orthonormal_family B u -> tau = frame_projector hB u ->
  h = \sum_i b (u i) (u i).
Proof.
move=> orth frame.
exact: (@allard_finite_mean_curvature_unique R n m M y h _ surface my mean
  (@allard_finite_mean_curvature_frame R n m M y b u surface my form orth frame)).
Qed.

(** Source for [aer_shape_trace]: blueprint lt:new-projection-field,
    item:lt:pf:A. A is the shape operator in direction z. *)
Lemma aer_shape_trace (A : H) (z : V) :
  (forall v, A (tau v) = A v) ->
  (forall v w, B (A v) w = B (b (tau v) (tau w)) z) ->
  tr A = B h z.
Proof.
move=> fixed pair.
have [u [orth frame fixu _ _]] := aer_tangent_frame.
have same v : A (P aer_tangent_plane v) = A v by rewrite aer_tangent_planeE fixed.
rewrite (aer_horizontal_trace same (eq_trans aer_tangent_planeE frame)).
rewrite (aer_mean_trace orth frame) (inner_symmetric hB _ z) (inner_sumr hB).
by apply: eq_bigr=> i _; rewrite pair !fixu (inner_symmetric hB).
Qed.

(** Source for [aer_mean_norm]: blueprint lt:new-projection-field,
    item:lt:pf:A. Estimate the m diagonal terms of the trace. *)
Lemma aer_mean_norm (c : R) :
  (forall v, Tan v -> N v = 1 -> N (b v v) <= c) -> N h <= m%:R * c.
Proof.
move=> bound.
have [u [orth frame _ tangent unit]] := aer_tangent_frame.
rewrite (aer_mean_trace orth frame).
apply: (le_trans (real_seminorm_sum (inner_norm_real_norm hB).1 _)).
have cn : \sum_(i < m) c = m%:R * c by rewrite sumr_const card_ord mulr_natl.
rewrite -cn; apply: ler_sum=> i _.
exact: bound _ (tangent i) (unit i).
Qed.
End ShapeTrace.
