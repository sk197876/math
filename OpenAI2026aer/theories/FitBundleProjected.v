(** OpenAI (2026), Lemma 7.1. The projected equations in the Fourier chart *)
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
From OpenAI2026aer Require Import FitGraphValues FitBlockCoordinates FitBlockBound
  FitBlockFormula FitBlockModes.
From mathcomp Require Import constructive_ereal ereal.
From Federer Require Import MetricSubsetBackground MeasureUP MeasureBasic MeasureAlmostUP
  MeasureRestriction RadonMeasureUP EuclideanCoordinateMetric.
From Allard Require Import AllardVarifolds AllardLocalVarifolds.
From OpenAI2026aer Require Import FitFields FitDominated FitGraphDisplacement FitPlaneWeight
  FitGraphPlanes FitRawProjected FitProjectedData FitFieldPrices FitProjectedModes FitEqual.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitBundleProjected.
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
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set (X n).
Local Notation L0 := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L0 -> GB).
Local Notation pos := (fun z : L0 => pt (inc z)).
Local Notation P0 z := (set_val (inc z).2 : Hom (E n) (E n)).
Local Notation u d := (j (e m d)).
Variables (a0 : E n) (y : E m) (b : E l) (s : R).
Local Notation h := (fun z : L0 => (s^-1 *: (p (pos z-a0)-y) : X m)).
Local Notation delta := (@aer_fit_displacement R n m p a0 y s l q b (vec f)).
Local Notation row := (@aer_fit_normal_row R n m p a0 y s l q F).
Local Notation v := (fun r (z : L0) => emb (delta (pos z) r)).
Local Notation H0 := (fun i j (z : L0) => emb (p (P0 z (u j)) i)).
Local Notation B0 := (fun r j (z : L0) => emb (q (P0 z (u j)) r)).
Local Notation S0 := (fun r j (z : L0) => emb (row (pos z) (P0 z (u j)) r)).
Local Notation Q0 := ((m+2)%:Z).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation Z := (@aer_fit_graph_flux R m l f Y).
Local Notation norm := (@complex_modulus R).
Local Notation gap x := (inner_norm (@euclidean_hom_inner_productP R n n)
  (P0 x-Q (pair (h x)))).
Variables (mu : set L0 -> \bar R) (carrier : set L0).
Variables (mass scale amp cap energy : R) (chi : E m -> R) (w : L0 -> C).
Variable data : @aer_fit_fields R m l.
Hypothesis integ : @aer_fit_integrated_fields R m l L0 mu h w v H0 B0 S0 data.
Local Notation D0 := (aer_fit_field_horizontal data).
Local Notation Y0 := (aer_fit_field_vertical data).
Local Notation A0 := (aer_fit_field_normal data).
Local Notation T0 := (aer_fit_field_tensor data).
Local Notation eqn := (@aer_fit_equal R m (-Q0-1)).
Local Notation div u := (fun k => \sum_(t<m) d t (u t) k).
Local Notation dom := (@aer_fit_dominated R L0 mu carrier).
Local Notation J0 := [the finType of 'I_l].
Local Notation defect := (@aer_fit_defect_weight R m L0 h J0 Z (grad f) H0 S0).
Local Notation mult := (1+m%:R*a).
Local Notation curv := (m%:R*(m%:R*(a*n%:R))).
Local Notation price := (@aer_fit_field_price R m mult curv energy cap).
Local Notation tilt := (fun z => chi (h z)*gap z).
Local Notation Adm := (@aer_fit_admits R m).
Hypotheses (high0 : Q0+1+1 <= t) (ap : 0 <= a) (sp : 0 <= scale)
  (positive : forall x, carrier x -> 0 <= chi (h x) <= 1)
  (wc : forall x, carrier x -> norm (w x) = scale*(chi (h x))^+2).


(** Source for [aer_fit_bundle_metric_error]: blueprint eq:ce:moment.
    Compare the projected plane and the graph plane at the
    same base coordinate. *)
Lemma aer_fit_bundle_metric_error x :
  carrier x ->
  (forall c k, norm (w x)*norm (V (Y c k) (h x)-H0 c k x) <= scale*tilt x) /\
  (forall r k, norm (w x)*norm (S0 r k x) <= scale*mult*tilt x).
Proof.
move=> cx.
have [first normal] := @aer_fit_plane_errors R m l T p q frame t f a Y
  high fc rf metric F M fields (inc x).2 (h x).
have ep : 0 <= gap x := inner_norm_nonnegative _ _.
have rule := @aer_fit_cut_first R m scale (chi (h x)) a (gap x)
  sp (@positive x cx) ap ep.
rewrite (@wc x cx).
split.
- have mp : 0 <= mult := addr_ge0 ler01 (mulr_ge0 (ler0n R m) ap).
  by move=> c k; exact (rule _ _ (first c k) (mulr_ge0 mp ep)).1.
by move=> r k; exact (rule _ _ ep (normal r k)).2.
Qed.

(** Source for [aer_fit_bundle_curvature_error]: blueprint eq:ce:moment.
    Keep the two factors of the energy cut-off in the
    quadratic error. *)
Lemma aer_fit_bundle_curvature_error r x :
  carrier x -> V (equation f Y r) (h x) = 0 ->
  norm (w x)*norm (defect r x) <= scale*curv*(tilt x)^+2.
Proof.
move=> cx zero.
have bd := @aer_fit_plane_quadratic R m l T p q frame t f a Y high fc rf metric
  F M fields (inc x).2 (h x) r zero.
rewrite (@wc x cx).
exact (@aer_fit_cut_second R m l scale (chi (h x)) a (gap x)
  sp (@positive x cx) _ bd).
Qed.

(** Source for [aer_fit_bundle_projected]: blueprint eq:ce:moment.
    The displacement is small on the carrier. Its weak
    elliptic equation has a quadratic error there, whereas
    the mass equation has an error of first order. *)
Theorem aer_fit_bundle_projected z :
  is_measure mu -> mu setT = mass%:E -> measure_almost_everywhere mu carrier ->
  0 <= mass -> 0 <= amp -> scale*mass <= cap -> Adm (Q0+1) z ->
  (forall x, carrier x -> N l (delta (pos x)) <= amp) ->
  (forall x, carrier x -> forall r, V (equation f Y r) (h x) = 0) ->
  dom tilt ((energy+1)*amp*mass) ->
  dom (fun x => (tilt x)^+2) (energy*amp^+2*mass) ->
  (forall i, eqn z (div (D0 i)) (fun _ => 0)) ->
  (forall r, eqn z (div (Y0 r)) (fun _ => 0)) ->
  (forall r i, eqn z (div (T0 r i)) (A0 r i)) ->
  @aer_fit_projected_data R m l data Z (grad f) Y z amp price.
Proof.
move=> hm total full mp ap0 cap0 cut height minimal0 first second hor ver moment.
have tp := le_trans (ltac:(by []) : (0:int) <= 3) high.
have le : Q0 <= t.
  have one : Q0 <= Q0+1 by rewrite lerDl ler01.
  have two : Q0+1 <= Q0+1+1 by rewrite lerDl ler01.
  exact (le_trans one (le_trans two high0)).
have [yc _ _] := metric.
have gc r j : Adm (Q0+1+1) (grad f r j).
  exists a; exact (aer_fit_wiener_order high0 (le_refl _) (aer_fit_slope_bound fc r j)).
have smooth r h0 j : Adm Q0 (Z r h0 j).
  have bd := @aer_fit_graph_flux_bound R m l t tp f Y a fc metric r h0 j.
  eexists; exact (aer_fit_wiener_order le (le_refl _) bd).
have inv c k : Adm Q0 (Y c k)
  by exists 2; exact (aer_fit_wiener_order le (le_refl _) (yc c k)).
have mp0 : 0 <= mult := addr_ge0 ler01 (mulr_ge0 (ler0n R m) ap).
have cp0 : 0 <= curv by rewrite !mulr_ge0 ?ap ?ler0n.
apply: (@aer_fit_raw_projected R m l L0 mu h w v H0 B0 S0 data integ
  carrier mass hm total full Z (grad f) gc Y z smooth inv cut
  tilt mult curv energy cap scale amp mp sp ap0 cap0 mp0 cp0)=> //.
- move=> x cx; rewrite (@wc x cx).
  exact (@aer_fit_cut_weight R scale (chi (h x)) sp (@positive x cx)).2.
- move=> r x cx; rewrite complex_modulus_real.
  exact (le_trans (@euclidean_coordinate_norm_bound R l r _) (height x cx)).
- by move=> c k x cx; exact ((aer_fit_bundle_metric_error cx).1 c k).
- by move=> r k x cx; exact ((aer_fit_bundle_metric_error cx).2 r k).
- by move=> r x cx; exact (aer_fit_bundle_curvature_error cx (minimal0 x cx r)).
by move=> r k x; exact (@aer_fit_plane_row R m l T p q frame t f a Y
  high fc rf metric F M fields (inc x).2 (h x) r k).
Qed.
End FitBundleProjected.
