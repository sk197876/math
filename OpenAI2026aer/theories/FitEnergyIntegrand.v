(** OpenAI (2026), Lemma 7.1. The displacement integrand controls the square of the gap *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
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
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
From Allard Require Import AllardOrthogonalProjectors.
From OpenAI2026aer Require Import FitProjectionMatrix.
From Federer Require Import EuclideanCoordinateMetric EuclideanHomCompositionBound.
From OpenAI2026aer Require Import FitBlockCoordinates.
From Allard Require Import AllardOrthogonalComplement.
From Federer Require Import MetricSubsetBackground InnerProductLaws HomInnerCoordinates.
From OpenAI2026aer Require Import RadialProjection TiltBlock.
From OpenAI2026aer Require Import FitGapEnergy FitBlockGap.
From OpenAI2026aer Require Import FitProjectedNormals FitProjectionTrace.
From OpenAI2026aer Require Import FitRowCurvature FitRowEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitEnergyIntegrand.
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
Variable S : G.
Local Notation proj := (set_val S : Hom (E n) (E n)).
Local Notation u d := (j (e m d)).
Local Notation v d := (i (e l d)).
Variable z : P.
Local Notation gap := (inner_norm (@euclidean_hom_inner_productP R n n) (proj-Q z)).
Local Notation normal w := (q w-z.1 (p w)).
Local Notation A := (@aer_fit_slope_matrix R m l z).
Local Notation w r := (@aer_fit_row_vector R m l p q z r).
Local Notation D := (@aer_fit_horizontal_block R m l p S).
Local Notation F r := (@aer_fit_hessian_matrix R m l z r).
Local Notation M := (@aer_fit_projected_matrix R m l T p q frame z).
Local Notation J0 := (Hom (E m) R^o).
Variables (delta : E l) (du : J0).


(** Source for [aer_fit_energy_row]: blueprint eq:ce:moment.
    Each term is the value of the variation obtained by testing
    one component of the displacement against its normal vector. *)
Definition aer_fit_energy_row (c : R) r :=
  c*N n (proj (w r))^+2+delta r*du (p (proj (w r)))-
  c*delta r*\tr (D *m F r).
Local Notation row := aer_fit_energy_row.

(** Source for [aer_fit_energy_bound]: blueprint eq:ce:moment.
    The undifferentiated cutoff is a square. The Hessian trace
    on the reference tangent plane vanishes by minimality. *)
Theorem aer_fit_energy_bound (chi a K B : R) :
  0 <= chi -> chi <= 1 -> 0 <= K ->
  N l delta <= a -> (forall t, `|du t| <= 2*chi*K*N m t) ->
  (forall r, \tr (M *m F r) = 0) ->
  (forall r i j, `|F r i j| <= B) ->
  chi^+2*gap^+2 <= 8*(\sum_(r<l) row (chi^+2) r)+
    @aer_fit_energy_price R l K (m%:R*(m%:R*B))*a^+2.
Proof.
move=> cp ca kp height cutoff minimal bd.
have norm r := le_trans (@euclidean_coordinate_norm_bound R l r delta) height.
have pos : 0 <= 2*chi*K by rewrite !mulr_ge0 ?ler0n.
have test r := @aer_fit_row_cutoff R m l T p q frame S z r du _ pos cutoff.
have trace r := @aer_fit_row_curvature R m l T p q frame S z r B (minimal r) (bd r).
exact (@aer_fit_energy_absorb R l gap chi a K (m%:R*(m%:R*B)) delta
  (fun r => N n (proj (w r))) (fun r => du (p (proj (w r))))
  (fun r => \tr (D *m F r)) cp ca norm test trace
  (@aer_fit_row_gap R m l T p q frame S z)).
Qed.
End FitEnergyIntegrand.
