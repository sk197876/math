(** OpenAI (2026), Lemma 7.1. Estimates for a single point and plane of the varifold *)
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
From Federer Require Import ComplexModulus ComplexScalarNorm.
From OpenAI2026aer Require Import FitGraphValues FitBlockCoordinates FitBlockBound
  FitBlockFormula FitBlockModes.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitGraphPlanes.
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
Variables (F : E m -> H) (M : E m -> J).
Local Notation pair x := (F x,M x).
Hypothesis fields : exists D, chart setT (vec f) F M D.
Variable S : G.
Local Notation P0 := (set_val S : Hom (E n) (E n)).
Local Notation u d := (j (e m d)).
Local Notation H0 d k := (emb (p (P0 (u k)) d)).
Local Notation B0 r k := (emb (q (P0 (u k)) r)).
Local Notation S0 x r k := (emb ((q (P0 (u k))-F x (p (P0 (u k)))) r)).
Local Notation D := (@aer_fit_horizontal_block R m l p S).
Local Notation B := (@aer_fit_vertical_block R m l p q S).
Local Notation norm := (@complex_modulus R).
Local Notation gap x := (inner_norm (@euclidean_hom_inner_productP R n n) (P0-Q (pair x))).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation Z := (@aer_fit_graph_flux R m l f Y).
Local Notation values := (@aer_fit_graph_values R m l T p q frame t f a Y
  high fc rf metric F M fields).


(** Source for [aer_fit_plane_row]: blueprint eq:ce:moment.
    Compute the normal row in terms of the two projection
    blocks and the Fourier series of the slope. *)
Lemma aer_fit_plane_row x r k :
  S0 x r k = B0 r k-(\sum_(b<m) V (grad f r b) x*H0 b k).
Proof.
have [first _ _] := values x.
rewrite -(@aer_fit_block_row_value R m l p q S (pair x) r k) first.
have entry (A G0 : 'M[C]_(l,m)) : (A-G0) r k = A r k-G0 r k
  by rewrite mxE mxE.
rewrite /aer_fit_block_normal entry [(_ *m _) r k]mxE.
rewrite [lift B r k]mxE [B r k]mxE; congr (_-_).
by apply: eq_bigr=> b _; rewrite [ev _ _ r b]mxE [lift _ b k]mxE [D b k]mxE.
Qed.

(** Source for [aer_fit_plane_errors]: blueprint eq:ce:moment.
    The two errors with one power of the tilt are the
    horizontal metric error and the normal component. *)
Lemma aer_fit_plane_errors x :
  (forall b k, norm (V (Y b k) x-H0 b k) <= gap x) /\
  (forall r k, norm (S0 x r k) <= (1+m%:R*a)*gap x).
Proof.
have [first inv _] := values x.
have [baseGap vertGap] := @aer_fit_complex_entry_gap R m l T p q frame S (pair x).
split.
- move=> b k.
  have bd := baseGap b k.
  rewrite inv [ev _ _ b k]mxE [lift D b k]mxE [D b k]mxE in bd.
  by rewrite -(real_seminorm_negate (@complex_modulus_real_norm R).1) opprB.
move=> r k.
have tp := le_trans (ltac:(by []) : (0:int) <= 3) high.
have slope0 r0 k0 : norm (lift (evS (pair x)) r0 k0) <= a.
  rewrite first [ev _ _ r0 k0]mxE.
  exact (aer_fit_function_bound x tp (aer_fit_slope_bound fc r0 k0)).
rewrite -(@aer_fit_block_row_value R m l p q S (pair x) r k) mulrDl mul1r -mulrA.
exact (@aer_fit_normal_bound R m l (lift (evS (pair x))) (lift (proj (pair x)))
  (lift D) (lift B) (gap x) a baseGap vertGap r k slope0).
Qed.

(** Source for [aer_fit_plane_quadratic]: blueprint eq:ce:moment.
    In the remaining contraction minimality cancels the
    zeroth order term. The drift cancels the linear term. *)
Theorem aer_fit_plane_quadratic x r :
  V (equation f Y r) x = 0 ->
  norm ((\sum_(h<l) \sum_(b<m) V (Z r h b) x*S0 x h b)-
    (\sum_(b<m) \sum_(c<m) V (d c (grad f r b)) x*H0 b c)) <=
  m%:R*(m%:R*(a*(n%:R*(gap x*gap x)))).
Proof.
move=> zero.
have [first inv second] := values x.
have tp := le_trans (ltac:(by []) : (0:int) <= 3) high.
have drift := @aer_fit_graph_flux_value R m l t tp f Y a fc metric r x.
rewrite -first -inv -second in drift.
have sym : (lift (evD (pair x) r))^T = lift (evD (pair x) r)
  by rewrite second aer_fit_hessian_value_symmetric.
have minimal : \tr (lift (proj (pair x)) *m lift (evD (pair x) r)) = 0
  by rewrite inv second -(aer_fit_nonlinear_trace tp _ _ fc metric).
have bd b c : norm (lift (evD (pair x) r) b c) <= a.
  rewrite second [ev _ _ b c]mxE.
  exact (aer_fit_function_bound x tp (aer_fit_hessian_bound r fc b c)).
have raw := @aer_fit_pointwise_flux_defect R m l T p q frame S (pair x) r a
  sym minimal bd.
apply: le_trans _ raw.
rewrite le_eqVlt; apply/orP; left; apply/eqP; congr (norm (_-_)).
- apply: eq_bigr=> h0 _; apply: eq_bigr=> b _.
  by rewrite -drift [ev _ _ h0 b]mxE aer_fit_block_row_value.
apply: eq_bigr=> b _; apply: eq_bigr=> c _.
rewrite -sym [(_^T) b c]mxE second [ev _ _ c b]mxE [lift D b c]mxE [D b c]mxE.
by [].
Qed.
End FitGraphPlanes.
