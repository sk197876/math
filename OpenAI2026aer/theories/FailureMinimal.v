(** OpenAI (2026), Lemma 7.2. Minimality of the dilated graph. *)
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
From OpenAI2026aer Require Import GluedJet GluedMean.
From OpenAI2026aer Require Import BaseDilation GluedMinimal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureMinimal.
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
Local Notation P := [the lmodType R of (H* J)%type].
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
Local Notation phi := (@aer_glued_mean R m l T p q frame).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation fields := (@aer_glued_fields R (E m) (E l) (N m) (N l)
  (GN m) (ON m l) OJ (GO m l) GJ).


(** Source for [aer_failure_projection]: blueprint
    eq:ce:physicalparameters. Orthogonal projection
    depends only on the first derivative. *)
Lemma aer_failure_projection (F : H) (M M' : J) : Q (F,M) = Q (F,M').
Proof.
rewrite /aer_glued_projection /allard_projection_formula_map /=.
have eqn : @aer_glued_projection_injective R m l T p q frame (F,M) =
    @aer_glued_projection_injective R m l T p q frame (F,M') by exact: Prop_irrelevance.
by rewrite eqn.
Qed.

(** Source for [aer_failure_mean]: blueprint
    eq:ce:physicalparameters. At fixed first derivative
    the trace is homogeneous in the Hessian. *)
Lemma aer_failure_mean (F : H) (M : J) (t : R) :
    phi (F,t *: M) = t *: phi (F,M).
Proof.
rewrite /aer_glued_mean scaler_sumr; apply: eq_bigr=> b _.
rewrite /aer_glued_acceleration (aer_failure_projection F (t *: M) M).
have eqn (v : E m) : i ((t *: M) v v) = t *: i (M v v).
  by rewrite !hom_scaleE -!hom_as_linearE linearZ.
rewrite eqn scalerBr; congr (_-_).
by rewrite -!hom_as_linearE linearZ.
Qed.

Variables (A : set (X m)) (f : E m -> E l) (c : R).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation D0 := (aer_base_dilation (0 : E m) c^-1).
Local Notation B := (D0 @^-1` A).

(** Source for [aer_failure_minimal]: blueprint
    ce:failed and eq:ce:physicalparameters. The two
    factors in the slope cancel. The second derivative
    is divided by the dilation factor. *)
Theorem aer_failure_minimal :
    0 < c -> minimal A f ->
    minimal [set z | A (c^-1 *: z)] (fun z => c *: f (c^-1 *: z)).
Proof.
move=> cp [F [M [D [[cf cm df dm dd] van]]]].
have eqn : (fun z : E m => c^-1 *: z) = D0.
  by apply: funext=> z; rewrite /aer_base_dilation addr0.
suff new : minimal B (fun z => c *: f (D0 z)).
  by rewrite -eqn in new.
exists (fun z => F (D0 z)),(fun z => c^-1 *: M (D0 z)),
  (fun z => c^-1 *: (c^-1 *: D (D0 z))).
split; last first.
  by move=> z hz; rewrite aer_failure_mean (van _ hz) scaler0.
split.
- exact (@aer_base_preimage_class R (E m) H (N m) (ON m l) (GN m) (GO m l)
    0 c^-1 A F 2 cf).
- exact (norm_class_scale c^-1 (@aer_base_preimage_class R (E m) J (N m) OJ
    (GN m) GJ 0 c^-1 A M 1 cm)).
- move=> z hz.
  have der := @aer_base_preimage_differential R (E m) (E l) (N m) (N l)
    (GN m) (GN l) 0 c^-1 A f z _ (df _ hz).
  by have := norm_differential_scale (GN m) (GN l) c der;
    rewrite scalerA mulfV ?(gt_eqF cp) // scale1r.
- move=> z hz.
  exact (@aer_base_preimage_differential R (E m) H (N m) (ON m l)
    (GN m) (GO m l) 0 c^-1 A F z _ (dm _ hz)).
move=> z hz.
exact (norm_differential_scale (GN m) GJ c^-1
  (@aer_base_preimage_differential R (E m) J (N m) OJ
    (GN m) GJ 0 c^-1 A M z _ (dd _ hz))).
Qed.
End FailureMinimal.
