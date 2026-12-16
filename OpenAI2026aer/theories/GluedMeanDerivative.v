(** OpenAI (2026), Proposition 7.3. The derivative of the mean along the graph *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import EuclideanHomOperator EuclideanHomRegularity ContinuousOperatorUP
  NormOperatorNormUP HomSpaceNormTopology LinearBasis HomInner HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth.
From OpenAI2026aer Require Import GluedOperator GluedProduct GluedJetPair
  GluedJetSubstitution OperatorCalculus.
From Federer Require Import NormRegularityFiniteSum.
From OpenAI2026aer Require Import GluedProjection.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean.
From Federer Require Import NormDifferentialChain NormDifferentialDirectional
  CriticalRelativeDifferentialLaws RelativeClassUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From OpenAI2026aer Require Import GluedTangentProjection TangentRegularity
  TangentTensor TensorTrace MeanField.
From Federer Require Import NormDifferentialSubtraction ProductInnerDifferential
  RealNormUP InnerNormedTopology InnerCauchy InnerNormInequalities HomNormBound.
From Allard Require Import AllardOrthogonalProjectors.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import ComparisonAdaptedProjections.
From OpenAI2026aer Require Import GluedSecondForm LiftMixed RelativeDerivative ShapeTrace.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedMeanDerivative.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation P := [the lmodType R of (H*J)%type].
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GH d s := (inner_norm_real_norm (@euclidean_hom_inner_productP R d s)).
Local Notation OJ := (@aer_glued_operator_norm R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation oj := (@aer_glued_operator_laws R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation NP := (@aer_glued_product_norm R H J (ON m l) OJ).
Local Notation GP := (@aer_glued_product_metric R H J (ON m l) OJ (GO m l) GJ).
Local Notation Id := (hom_of_linear (linear_id (E m))).
Local Notation L := (fun z : P => j + hom_comp i z.1).
Local Notation Q := (@aer_glued_projection R m l T p q frame).
Local Notation h z v := (p (Q z v)).
Variables (a : X n) (A : set (X m)) (f : E m -> E l).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation g := (@aer_glued_graph R m l p q a f).
Local Notation S := (g @` A : set (X n)).
Local Notation W := (horizontal @^-1` A : set (X n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation V := (Hom (E n) (E n)).
Local Notation Y := (Hom (E n) V).
Hypotheses (oa : open A) (convex : is_inner_convex A)
  (cf : norm_class (GN m) (GN l) A f 2%N).
Local Notation chart := (@aer_glued_graph_chart R m l T p q a frame f A 2 oa cf).
Local Notation high := (@aer_glued_graph_manifold R m l T p q a frame f A 2 oa cf isT convex).
Variables (F : E m -> H) (M : E m -> J).
Hypotheses (df : forall x, A x -> has_norm_differential (N m) (N l) A f x (F x))
  (dm : forall x, A x -> has_norm_differential (N m) (ON m l) A F x (M x)).
Local Notation pair := (fun x => (F x,M x)).
Local Notation T0 := (fun x => L (pair x)).
Local Notation P0 := (fun x => Q (pair x)).
Variables (Xi : E n -> Y) (D : E n -> V).
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (der : @aer_tangential_derivative R n m S (aer_mean_field Xi) D).
Local Notation phi := (@aer_glued_mean R m l T p q frame).
Local Notation mean := (fun x => phi (pair x)).
Local Notation normal := (@aer_normal_derivative R n m S D).
Local Notation HS := (hom_norm (IP n) (IP n) (he n)).


(** Source for [aer_glued_derivative]: blueprint ce:center,
    eq:ce:geometry. Extend the mean by keeping it constant on
    vertical fibres. Precompose the differential of this
    extension by the tangent projector. *)
Lemma aer_glued_derivative x Z :
  A x -> has_norm_differential (N m) (N n) A mean x Z ->
  D (g x) = hom_comp (hom_comp Z p) (tau (g x)).
Proof.
move=> ax dz.
have [sx wx] := norm_coordinate_backward_membership chart ax.
have inside := (norm_class_continuous (norm_coordinate_class_forward chart) wx).1.
have bp := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (GN n) (GN m)
  n (e n) (he n) p.
have aff : has_norm_differential (N n) (N m) W horizontal (g x) p.
  have bd := norm_differential_subtract (GN n) (GN m)
    (norm_differential_linear (GN n) (GN m) inside bp)
    (norm_differential_constant (GN n) (GN m) (p a) inside).
  rewrite subr0 in bd.
  by apply: (norm_differential_domain_agreement (GN n) _ bd)=> z _;
    rewrite (linB (hom_linear p)).
have dz0 : has_norm_differential (N m) (N n) A mean (horizontal (g x)) Z.
  by rewrite (norm_coordinate_cancel chart ax).
have ext := @norm_differential_compose_on R (E n) (E m) (E n) (N n) (N m) (N n)
  (GN n) (GN m) (GN n) W A horizontal mean (g x) p Z (fun _ hx => hx) aff dz0.
apply: (@der W (fun z => mean (horizontal z)) (g x) _ sx _ ext).
move=> y [v av <-] _.
rewrite (norm_coordinate_cancel chart av).
exact (@aer_glued_mean_identity R m l T p q frame a A f oa convex cf F M df dm Xi tensor v av).
Qed.

(** Source for [aer_glued_normal_bound]: blueprint ce:center,
    eq:ce:geometry. The normal projection does not increase
    length. Sum squares over a tangent orthonormal basis. *)
Theorem aer_glued_normal_bound x Z K :
  A x -> has_norm_differential (N m) (N n) A mean x Z ->
  0 <= K -> (forall v, N n (Z v) <= K*N m v) ->
  HS (normal (g x)) <= Num.sqrt (m%:R : R)*K.
Proof.
move=> ax dz kp bound.
have sx := (norm_coordinate_backward_membership chart ax).1.
pose B := @aer_tangent_plane R n m S (g x) high sx.
have eqn : set_val B = tau (g x) := aer_tangent_planeE high sx.
have law v : D (g x) v = Z (p (set_val B v)).
  by rewrite (aer_glued_derivative ax dz) !hom_compE eqn.
have value v : normal (g x) v = D (g x) v-set_val B (D (g x) v).
  by rewrite /aer_normal_derivative (linB (hom_eval_linear _)) hom_compE eqn.
apply: (@aer_horizontal_hilbert_bound R n m B _ _ kp).
- move=> v; by rewrite !value !law (orthogonal_projector_idempotent (projection_grassmannP B)).
move=> u fixed unit; rewrite value.
apply: (@aer_normal_test R n m B (D (g x) u) K kp)=> w _.
have step := (menne_projection_contract (mk2_8_2_projections_menne frame) u).1.
have estimate : N n (D (g x) u) <= K.
  rewrite law fixed.
  by apply: (le_trans (bound _) _); apply: ler_piMr=> //; rewrite -unit.
exact (le_trans (inner_cauchy (IP n) _ _) (ler_wpM2r (inner_norm_nonnegative (IP n) _) estimate)).
Qed.
End GluedMeanDerivative.
