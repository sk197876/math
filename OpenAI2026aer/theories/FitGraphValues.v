(** OpenAI (2026), Lemma 7.1. Differentials and projected coefficients of the periodic representative *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology ring.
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
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection FitProjectionMatrix FitGramFormula FitProjectionTrace FitProjectionComplex FitMeanTrace GluedMinimal
  FitWeight FitWiener FitCharacter FitConjugate FitIteration FitMatrix FitMetric FitMetricReal
  FitLaplacian FitGraphJets FitMinimalEquation FitGraphReality FitRealIteration FitVector FitColumns.
From Federer Require Import NormRegularityLocal.
From Federer Require Import ComplexScalarUP ComplexScalarSealed ComplexScalarLaws.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
From OpenAI2026aer Require Import FitGraphMinimal FitBlockComplex FitGraphFlux FitEvaluation
  FitDriftFormula.
From Federer Require Import ComplexModulus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitGraphValues.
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
Local Notation ip d := (@euclidean_inner_product R d).
Local Notation bil d := (inner_bilinear (IP d)).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation re := (@ComplexScalars.re R).
Local Notation lift := (map_mx emb).
Local Notation V := (@aer_fit_function R m).
Local Notation system := (@aer_fit_system R m 'I_l).
Local Notation real := (@aer_fit_real_system R m 'I_l).
Local Notation grad := (@aer_fit_slope R m l).
Local Notation hess := (@aer_fit_hessian R m l).
Local Notation ev := (@aer_fit_matrix_value R m).
Local Notation vec := (@aer_fit_vector R m l).
Local Notation equation := (@aer_fit_nonlinear R m l).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation evS := (@aer_fit_slope_matrix R m l).
Local Notation evD := (@aer_fit_hessian_matrix R m l).


Local Notation chart := (@aer_glued_fields R (E m) (E l) (N m) (N l)
  (GN m) (ON m l) OJ (GO m l) GJ).
Local Notation proj := (@aer_fit_projected_matrix R m l T p q frame).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Variables (t : int) (f : 'I_l -> coeff) (a : R) (Y : 'I_m -> 'I_m -> coeff).
Hypotheses (high : 3 <= t) (fc : system (t+2) f a) (rf : real f)
  (metric : aer_fit_metric t (grad f) Y a).


(** Source for [aer_fit_graph_fields]: blueprint eq:ce:moment.
    A single global choice of derivatives is used on the
    fitting patch and on its collar. *)
Lemma aer_fit_graph_fields :
  norm_class (GN m) (GN l) setT (vec f) 3%N /\
  exists F M D, chart setT (vec f) F M D.
Proof.
have lo : (5:int) <= t+2 := lerD high (le_refl 2).
have five : system 5 f a by move=> i; exact (aer_fit_wiener_order lo (le_refl _) (fc i)).
have cf := (@aer_fit_vector_jet R m l 3 f a five).1.
split=> //.
exact (@aer_glued_fields_exist R (E m) (E l) (N m) (N l)
  (GN m) (GN l) (ON m l) OJ (GO m l) GJ (op m l) oj setT (vec f) cf).
Qed.

Variables (F : E m -> H) (M : E m -> J).
Local Notation pair x := (F x,M x).
Hypothesis fields : exists D, chart setT (vec f) F M D.

(** Source for [aer_fit_graph_values]: blueprint eq:ce:moment.
    All three coefficient matrices agree with the corresponding
    real matrices after scalar extension. *)
Theorem aer_fit_graph_values x :
  [ /\ lift (evS (pair x)) = ev (grad f) x,
    lift (proj (pair x)) = ev Y x &
    forall r, lift (evD (pair x) r) = ev (hess f r) x ].
Proof.
have [D chart0] := fields.
have [first second] := @aer_fit_graph_matrices R m l setT t f a F M D x high fc rf chart0 I.
split=> //; symmetry.
apply: (@aer_fit_reference_metric R m l T p q frame (pair x) (ev Y x)).
have [_ _ inv] := metric; by rewrite first; exact (inv x).
Qed.

(** Source for [aer_fit_graph_hessian_bound]: blueprint eq:ce:moment.
    The same Fourier norm bounds the entries of the actual
    graph Hessian without a loss at the edge of the patch. *)
Lemma aer_fit_graph_hessian_bound x r i j :
  `|evD (pair x) r i j| <= a.
Proof.
have [_ _ second] := aer_fit_graph_values x.
have tp := le_trans (ltac:(by []) : (0:int) <= 3) high.
have bd := aer_fit_function_bound x tp (aer_fit_hessian_bound r fc i j).
have eqn := congr1 (fun X0 : 'M[C]_m => X0 i j) (second r).
rewrite [lift _ i j]mxE [ev _ _ i j]mxE in eqn.
by rewrite -eqn complex_modulus_real in bd.
Qed.

(** Source for [aer_fit_graph_hessian_trace]: blueprint eq:ce:moment.
    The Fourier graph equation is exactly the trace required
    in the displacement estimate. *)
Lemma aer_fit_graph_hessian_trace x r :
  V (equation f Y r) x = 0 ->
  \tr (proj (pair x) *m evD (pair x) r) = 0.
Proof.
move=> zero; have [_ inverse second] := aer_fit_graph_values x.
have tp := le_trans (ltac:(by []) : (0:int) <= 3) high.
apply: (@aer_fit_complex_trace_zero R m l T p q frame (pair x) r).
by rewrite inverse second -(aer_fit_nonlinear_trace tp _ _ fc metric).
Qed.
End FitGraphValues.
