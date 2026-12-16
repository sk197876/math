(** MK2, Remark 3.7. Smooth a Lipschitz parameter curve using
    Federer's 4.1.2, keeping the Lipschitz bound and obtaining
    convergence to its actual derivative almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanOneCoordinate EuclideanOneNormDifferential
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground
  ExtendedRealOrderTopology RealNormUP NormDifferentialUP NormRegularity
  NormRegularityLinearMaps NormedCurveDerivativeUP CurrentMapDifferential
  MeasureAlmostUP MeasureAlmostBasic MeasurePushforward LebesgueScalarMeasure
  EuclideanLebesgue EuclideanLebesgueDimensions SmoothingKernelSealed
  SmoothingDilationSealed SmoothingConvolutionUP AmbientLipschitzSmoothingFamily
  CurrentLipschitzLebesgueActionSmoothingAE.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntrinsicCurveSmoothing.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation U := (R_n R 1).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation N1 := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hN1 := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation embed := (@euclidean_one_embed R).
Local Notation project := (@euclidean_one_project R).
Local Notation unit := (@coordinate_basis R 1 ord0).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation phi := (@SmoothingKernel.value R 1).
Local Notation kernel := (@SmoothingDilation.value R 1 phi).

(** Source for [mk2_lipschitz_curve_smoothings]: regularisation of
    the actual parameter curve in MK2 3.7, using Federer 4.1.2.
    The Euclidean coordinate line carries precisely scalar Lebesgue
    measure. At each original point of differentiability outside a
    null set, its actual derivative is the limit of the derivatives
    of the smoothings. *)
Theorem mk2_lipschitz_curve_smoothings (C : R -> E) L :
  0 <= L -> (forall t u, N (C t-C u) <= L*`|t-u|) ->
  exists B : R -> R -> E, exists V : R -> R -> E,
    (forall e, 0 < e -> norm_class_all_orders hAbs hN setT (B e)) /\
    (forall e, 0 < e -> forall t, has_normed_curve_derivative N (B e) t (V e t)) /\
    (forall e, 0 < e -> forall t u, N (B e t-B e u) <= L*`|t-u|) /\
    (forall e, 0 < e -> forall t, N (B e t-C t) <= L*e) /\
    measure_almost_everywhere mu [set t | forall v,
      has_normed_curve_derivative N C t v -> forall eta : R, 0 < eta ->
      exists delta : R, 0 < delta /\ forall e, 0 < e -> e < delta -> N (V e t-v) < eta].
Proof.
move=> hL hLip.
pose F := fun z : U => C (project z).
have hProjection (z w : U) : N1 (z-w) = `|project z-project w|.
  by rewrite euclidean_one_norm_coordinate /euclidean_one_project !ffunE.
have hF z w : N (F z-F w) <= L*N1 (z-w).
  by rewrite hProjection; exact: hLip.
have hExists e : exists G : U -> E,
    0 < e ->
    is_smoothing_convolution hN (kernel e) F G /\
    norm_class_all_orders hN1 hN setT G /\
    (forall z w, N (G z-G w) <= L*N1 (z-w)) /\
    forall z, N (G z-F z) <= L*e.
  case: (pselect (0 < e))=> he.
  - have [G hG] := @ambient_lipschitz_smoothing_family_exists R 1 n
      (fun _ => F) L hL (fun _ => hF) (fun _ => e) (fun _ => he).
    have [hConv [hSmooth [hBound hError]]] := hG.
    exists (G 0%N); move=> _; split; first exact (hConv 0%N).
    split; first exact (hSmooth 0%N).
    split; [exact (hBound 0%N) | exact (hError 0%N)].
  - by exists F; move=> h; exact: False_rect _ (he h).
have [G hG] := choice hExists.
pose B := fun e t => G e (embed t).
pose V := fun e t => @current_map_differential R 1 n setT (G e) (embed t) unit.
have hEmbedLinear : linear (fun t : R^o => embed t).
  by move=> c t u; apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE.
pose J := @HomMap R R^o U (fun t => embed t) (introT (asboolP _) hEmbedLinear).
have hJ : norm_bounded_linear abs N1 J.
  exists 1; split; first exact: ler01.
  by move=> t; change (N1 (embed t) <= 1 * `|t|); rewrite mul1r
    euclidean_one_norm_coordinate /euclidean_one_embed ffunE.
exists B,V; split.
  move=> e he k; exact (@norm_class_precompose_linear R R^o U E abs N1 N hAbs hN1 hN
    setT (G e) J k hJ ((hG e he).2.1 k)).
split.
  move=> e he t.
  apply/(@euclidean_one_differential_curve_iff R n (B e) t _).
  have hBComp : (fun z : U => B e (project z)) = G e.
    by apply: funext=> z; rewrite /B euclidean_one_projectK.
  rewrite hBComp.
  exact (@current_map_differential_actual R 1 n setT (G e) (hG e he).2.1 (embed t) I).
split.
  move=> e he t u.
  have hDist : N1 (embed t-embed u) = `|t-u|
    by rewrite hProjection !euclidean_one_embedK.
  rewrite /B -hDist; exact: (hG e he).2.2.1.
split.
  move=> e he t.
  have h := (hG e he).2.2.2 (embed t).
  by rewrite /F euclidean_one_embedK in h.
have hAE := @current_lipschitz_lebesgue_action_smoothing_direction_ae R 1 n F L hL hF
  phi (@SmoothingKernel.laws R 1) kernel (@SmoothingDilation.laws R 1 phi)
  G (fun e he => (hG e he).1) unit.
change (@euclidean_lebesgue_measure R 1) with (@positive_euclidean_lebesgue_measure R 0) in hAE.
rewrite /measure_almost_everywhere positive_euclidean_lebesgue_first /measure_pushforward in hAE.
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ hAE).
move=> t ht v hv eta hEta.
have hLin : linear (fun z : U => (project z) *: v).
  by move=> c z w; rewrite /euclidean_one_project !ffunE scalerDl scalerA.
pose D := @HomMap R U E (fun z => (project z) *: v) (introT (asboolP _) hLin).
have hValue : D unit = v.
  by change ((project unit) *: v = v); rewrite /euclidean_one_project /coordinate_basis ffunE eqxx scale1r.
have hD : has_norm_differential N1 N setT F (embed t) D.
  apply/(@euclidean_one_differential_curve_iff R n C t D).
  by rewrite hValue.
have [d [hd hClose]] := ht D hD eta hEta.
exists d; split=> // e he hSmall.
by rewrite /V -hValue; exact: (hClose e he hSmall).
Qed.
End IntrinsicCurveSmoothing.
