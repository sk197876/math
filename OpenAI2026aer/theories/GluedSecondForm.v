(** OpenAI (2026), Proposition 7.3. The second fundamental form of the graph *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedSecondForm.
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


(** Source for [aer_glued_graph_acceleration]: blueprint ce:center,
    eq:ce:geometry. Differentiate the vector obtained by pushing a
    fixed horizontal vector forward under the graph map. *)
Lemma aer_glued_graph_acceleration x w :
  A x -> exists D,
    has_norm_differential (N m) (N n) A (fun z => T0 z w) x D /\
    forall v, D v = i (M x v w).
Proof.
move=> ax.
have [D [dd val]] := @aer_fixed_differential R (E m) (E l) (N m) (N l)
  (GN m) (GN l) (ON m l) (GO m l) (op m l)
  (E m) (N m) (GN m) A F x (M x) w (@dm _ ax).
have bi := @norm_finite_linear_bounded R (E l) (E n) (N l) (N n) (GN l) (GN n)
  l (e l) (he l) i.
have lift := norm_differential_postcompose (GN m) dd bi.
have add := norm_differential_add (GN n)
  (norm_differential_constant (GN m) (GN n) (j w) (norm_differential_interior dd)) lift.
rewrite add0r in add.
exists (hom_comp i D); split; last by move=> v; rewrite hom_compE val.
exact add.
Qed.

(** Source for [aer_glued_form_identity]: blueprint ce:center,
    eq:ce:geometry. Differentiate the identity that the tangent
    projector fixes the pushed vector field. Subtract the tangent
    part of the resulting acceleration. *)
Lemma aer_glued_form_identity x (U : set (E n)) (B : E n -> V) (D : Y) :
  A x -> (forall y, S y -> U y -> B y = tau y) ->
  has_norm_differential (N n) (ON n n) U B (g x) D ->
  forall v w, D (T0 x v) (T0 x w) = i (M x v w) - P0 x (i (M x v w)).
Proof.
move=> ax same db v w.
have dg := @aer_glued_graph_differential R m l p q a f A x (F x) (@df _ ax).
have comp := norm_differential_chain (GN m) (GN n) (GO n n) dg db.
pose Z := [set z | A z /\ U (g z)].
have [K [dk eval]] := aer_glued_graph_acceleration w ax.
have dk0 := norm_differential_restrict (fun z (hz : Z z) => hz.1)
  (norm_differential_interior comp) dk.
have [C [dc value]] := @aer_apply_differential R (E n) (E n) (N n) (N n)
  (GN n) (GN n) (ON n n) (GO n n) (op n n) (E m) (N m) (GN m)
  Z (fun z => B (g z)) (fun z => T0 z w) x (hom_comp D (T0 x)) K comp dk0.
have eqn z (hz : Z z) : B (g z) = P0 z.
  have sz : S (g z) by exists z; [exact hz.1|].
  rewrite (same _ sz hz.2).
  exact (@aer_glued_tangent_projection R m l T p q frame a A f oa convex cf
    z (pair z) hz.1 (@df _ hz.1)).
have law z (hz : Z z) : B (g z) (T0 z w) = T0 z w.
  rewrite (eqn _ hz); exact (@aer_glued_projection_fixed R m l T p q frame (pair z) w).
have same0 := norm_differential_unique (GN m) (GN n)
  (norm_differential_domain_agreement (GN m) law dc) dk0.
have zx : Z x := norm_domain_interior_member (GN m) (norm_differential_interior comp).
have out := value v.
rewrite same0 hom_compE eval (eqn _ zx) in out.
by rewrite [Y0 in _ = Y0 - _]out addrK.
Qed.

Variables (Xi : E n -> Y).
Hypothesis tensor : @aer_reference_tensor R n m S Xi.

(** Source for [aer_glued_second_form]: blueprint ce:center,
    eq:ce:geometry. Project an ambient vector before applying
    the identity to the local representative of the projector. *)
Lemma aer_glued_second_form x v :
  A x -> Xi (g x) v v =
    @aer_glued_acceleration R m l T p q frame (pair x) v -
      P0 x (@aer_glued_acceleration R m l T p q frame (pair x) v).
Proof.
move=> ax.
have sx := (norm_coordinate_backward_membership chart ax).1.
have [U [B [ux [cb equal]]]] := @aer_tangent_projector_class R n m 0 S high (g x) sx.
have [F0 smooth] := (norm_class_firstP (GN n) (GO n n) U B).1 cb.
have db := norm_class_one_differential smooth ux.
have same y (sy : S y) (uy : U y) := esym (equal _ sy uy).2.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S (g x) high sx.
have val := @aer_tensor_extension_value R n m S high U B (g x) _ b sx same db form v v.
have proj := @aer_glued_tangent_projection R m l T p q frame a A f oa convex cf
  x (pair x) ax (@df _ ax).
rewrite (@tensor _ sx b form) -val aer_tensor_extensionE proj.
have rule := @aer_glued_form_identity x U B _ ax same db (h (pair x) v) (h (pair x) v).
by rewrite (@aer_glued_projection_range R m l T p q frame (pair x) v) in rule.
Qed.

(** Source for [aer_glued_mean_identity]: blueprint ce:center,
    eq:ce:geometry. The ambient trace is the smooth function
    of the first two graph differentials. *)
Theorem aer_glued_mean_identity x :
  A x -> aer_mean_field Xi (g x) = @aer_glued_mean R m l T p q frame (pair x).
Proof.
move=> ax; rewrite /aer_mean_field /aer_tensor_trace /aer_glued_mean.
by apply: eq_bigr=> u _; exact (@aer_glued_second_form x _ ax).
Qed.
End GluedSecondForm.
